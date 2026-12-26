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

/-! ### 5. Smooth Pointwise Horizon Reduction of `ker (subextremalPSubCLM)` and `ker (subextremalQShearCLM)` -/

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

lemma eq_zero_of_evenRetract_smooth {r : ℕ} {g : SmoothSphereFn}
    (hev : SmoothSphereFn.halfTurnLinear g = g)
    (h0 : evenRetractCLM r (smoothToSphereH r g) = 0) :
    g = 0 := by
  let ue : SphereEvenH r := ⟨smoothToSphereH r g,
    (mem_sphereEvenSubmodule_iff r _).mpr (by rw [halfTurnCLM_smooth, hev])⟩
  have heq : evenRetractCLM r (smoothToSphereH r g) = ue := evenRetractCLM_subtype ue
  rw [heq] at h0
  exact smoothToSphereH_injective r (congrArg Subtype.val h0)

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

/-- Smooth uniformization pullbacks `unifPullSym2Smooth` and `unifPullScalarSmooth`. -/
def unifPullSym2Smooth (b : ℝ) (W : Sym2KillingL) : Sym2KillingL :=
  fun d e => ∑ a : Fin 3, ∑ m : Fin 3,
    (thetaConfInvSmooth b * thetaPullMatSmooth b d a * thetaPullMatSmooth b e m) *
      thetaPullSmooth b (W a m)

def unifPullScalarSmooth (b : ℝ) (g₀ : SmoothSphereFn) : SmoothSphereFn :=
  (-1 / 2 : ℝ) • ((thetaConfInvSmooth b * thetaConfInvSmooth b) * thetaPullSmooth b g₀)

lemma unifPullSym2CLM_smooth (b : ℝ) (hb : |b| < 1) (r : ℕ) (W : Sym2KillingL) :
    unifPullSym2CLM b hb r (smoothToSym2KillingH r W) =
      smoothToSym2KillingH r (unifPullSym2Smooth b W) := by
  ext d e
  unfold unifPullSym2CLM unifPullSym2Smooth
  simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    projKillingMatCLM_apply, smoothToSym2KillingH, thetaPullbackCLM_smooth, mulSmoothCLM_smooth]
  change (∑ a : Fin 3, ∑ m : Fin 3, smoothToSphereHLM r _) = smoothToSphereHLM r _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => (map_sum (smoothToSphereHLM r) _ _).symm

lemma unifPullScalarCLM_smooth (b : ℝ) (hb : |b| < 1) (r : ℕ) (g₀ : SmoothSphereFn) :
    unifPullScalarCLM b hb r (smoothToSphereH r g₀) =
      smoothToSphereH r (unifPullScalarSmooth b g₀) := by
  unfold unifPullScalarCLM unifPullScalarSmooth
  simp [thetaPullbackCLM_smooth, mulSmoothCLM_smooth, smoothToSphereH_smul, thetaPullSmooth]

lemma halfTurnLinear_thetaPullSmooth (b : ℝ) (g : SmoothSphereFn) :
    SmoothSphereFn.halfTurnLinear (thetaPullSmooth b g) =
      thetaPullSmooth b (SmoothSphereFn.halfTurnLinear g) := by
  ext c p
  change g.chart c (thetaFwd b (halfTurn2 p)) = g.chart c (halfTurn2 (thetaFwd b p))
  rw [thetaFwd_halfTurn2]

lemma halfTurnLinear_unifPullSym2Smooth (b : ℝ) (W : Sym2KillingL)
    (hht : ∀ a m : Fin 3, SmoothSphereFn.halfTurnLinear (W a m) =
      (killHalfTurnSign a * killHalfTurnSign m) • W a m) :
    ∀ d e : Fin 3, SmoothSphereFn.halfTurnLinear (unifPullSym2Smooth b W d e) =
      (killHalfTurnSign d * killHalfTurnSign e) • unifPullSym2Smooth b W d e := by
  intro d e
  unfold unifPullSym2Smooth
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have htp : thetaPullSmooth b ((killHalfTurnSign a * killHalfTurnSign m) • W a m) =
      (killHalfTurnSign a * killHalfTurnSign m) • thetaPullSmooth b (W a m) := by
    ext c p; rfl
  simp only [SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_thetaConfInvSmooth,
    halfTurnLinear_thetaPullMatSmooth, halfTurnLinear_thetaPullSmooth, hht a m, htp]
  ext c p
  simp only [SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart]
  have hsa := killHalfTurnSign_sq a
  have hsm := killHalfTurnSign_sq m
  linear_combination
    (killHalfTurnSign d * killHalfTurnSign e * killHalfTurnSign m ^ 2 *
      (thetaConfInvSmooth b).chart c p * (thetaPullMatSmooth b d a).chart c p *
      (thetaPullMatSmooth b e m).chart c p * (thetaPullSmooth b (W a m)).chart c p) * hsa +
    (killHalfTurnSign d * killHalfTurnSign e *
      (thetaConfInvSmooth b).chart c p * (thetaPullMatSmooth b d a).chart c p *
      (thetaPullMatSmooth b e m).chart c p * (thetaPullSmooth b (W a m)).chart c p) * hsm

lemma halfTurnLinear_unifPullScalarSmooth (b : ℝ) (g₀ : SmoothSphereFn)
    (hg₀ : SmoothSphereFn.halfTurnLinear g₀ = g₀) :
    SmoothSphereFn.halfTurnLinear (unifPullScalarSmooth b g₀) = unifPullScalarSmooth b g₀ := by
  unfold unifPullScalarSmooth
  rw [map_smul, SmoothSphereFn.halfTurnLinear_mul, SmoothSphereFn.halfTurnLinear_mul,
      halfTurnLinear_thetaConfInvSmooth, halfTurnLinear_thetaPullSmooth, hg₀]

/-- Explicit planar representation, `g_ℋ(b)`-tracefreeness, and injectivity of `unifPullSym2Smooth b W₀`
for `W₀ = roundSpin2SynthSmooth f₁ f₂`. -/
lemma planar_unifPullSym2Smooth_tracefree_and_inj (b : ℝ) (hb : |b| < 1)
    (f₁ f₂ : SmoothSphereFn)
    (hf₁ : SmoothSphereFn.halfTurnLinear f₁ = f₁)
    (hf₂ : SmoothSphereFn.halfTurnLinear f₂ = f₂) :
    let W₀ := roundSpin2SynthSmooth f₁ f₂
    let H := unifPullSym2Smooth b W₀
    let H22 := fun c => planar22OfKilling c (fun a d => (H a d).chart c)
    let H23 := fun c => planar23OfKilling c (fun a d => (H a d).chart c)
    let H33 := fun c => planar33OfKilling c (fun a d => (H a d).chart c)
    (∀ (c : Bool) (p : Pt2),
      H22 c (halfTurn2 p) = H22 c p ∧
      H23 c (halfTurn2 p) = H23 c p ∧
      H33 c (halfTurn2 p) = H33 c p) ∧
    (∀ (c : Bool) (p : Pt2),
      unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
        unitKerrHorInv33 b p * H33 c p = 0) ∧
    ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0) →
      ∀ a d : Fin 3, W₀ a d = 0) := by
  intro W₀ H H22 H23 H33
  obtain ⟨_, _, _, hW_ht, hW_ch⟩ := roundSpin2SynthSmooth_props f₁ f₂ hf₁ hf₂
  have hH_ht := halfTurnLinear_unifPullSym2Smooth b W₀ hW_ht
  let W22 : Bool → Pt2 → ℝ := fun c q' =>
    (1 / 2 : ℝ) *
      (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
       planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
  let W23 : Bool → Pt2 → ℝ := fun c => planar23OfKilling c (fun a m => (W₀ a m).chart c)
  have hH_chart : ∀ (c : Bool) (d e : Fin 3) (p : Pt2),
      (H d e).chart c p =
        let q := thetaFwd b p
        let J11 := dThetaFwd11 b p
        let J12 := dThetaFwd12 b p
        let J22 := dThetaFwd22 b p
        killingChartOfPlanar c
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 ^ 2 * W22 c q + 2 * J11 * J12 * W23 c q - J12 ^ 2 * W22 c q))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 * J12 * W22 c q + (J11 * J22 + J12 ^ 2) * W23 c q - J12 * J22 * W22 c q))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J12 ^ 2 * W22 c q + 2 * J12 * J22 * W23 c q - J22 ^ 2 * W22 c q))
          d e p := by
    intro c d e p
    have hinv_c : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
    have hpull_c : ∀ i j : Fin 3, (thetaPullMatSmooth b i j).chart c p = thetaPullMatChart b i j c p :=
      fun _ _ => rfl
    have hW_at_q : ∀ a m : Fin 3, (W₀ a m).chart c (thetaFwd b p) =
        killingChartOfPlanar c (W22 c) (W23 c) (fun q' => -W22 c q') a m (thetaFwd b p) :=
      fun a m => hW_ch c a m (thetaFwd b p)
    have hsum_eq :
        (H d e).chart c p =
          (thetaConfFactor b p)⁻¹ *
            ∑ a : Fin 3, ∑ m : Fin 3,
              thetaPullMatChart b d a c p * thetaPullMatChart b e m c p *
                killingChartOfPlanar c (W22 c) (W23 c) (fun q' => -W22 c q') a m (thetaFwd b p) := by
      dsimp [H]; unfold unifPullSym2Smooth
      simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, thetaPullSmooth_chart,
        hinv_c, hpull_c, hW_at_q]
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_eq, sum_thetaPullMat_killingChartOfPlanar]
    unfold killingChartOfPlanar; dsimp only; ring
  have hH_planar : ∀ (c : Bool) (p : Pt2),
      let q := thetaFwd b p
      let J11 := dThetaFwd11 b p
      let J12 := dThetaFwd12 b p
      let J22 := dThetaFwd22 b p
      H22 c p = (thetaConfFactor b p)⁻¹ *
        (J11 ^ 2 * W22 c q + 2 * J11 * J12 * W23 c q - J12 ^ 2 * W22 c q) ∧
      H23 c p = (thetaConfFactor b p)⁻¹ *
        (J11 * J12 * W22 c q + (J11 * J22 + J12 ^ 2) * W23 c q - J12 * J22 * W22 c q) ∧
      H33 c p = (thetaConfFactor b p)⁻¹ *
        (J12 ^ 2 * W22 c q + 2 * J12 * J22 * W23 c q - J22 ^ 2 * W22 c q) := by
    intro c p
    have hp := planarOfKilling_killingChartOfPlanar c
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd11 b p) ^ 2 * W22 c (thetaFwd b p) +
         2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 c (thetaFwd b p) -
         (dThetaFwd12 b p) ^ 2 * W22 c (thetaFwd b p)))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        (dThetaFwd11 b p * dThetaFwd12 b p * W22 c (thetaFwd b p) +
         (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 c (thetaFwd b p) -
         dThetaFwd12 b p * dThetaFwd22 b p * W22 c (thetaFwd b p)))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd12 b p) ^ 2 * W22 c (thetaFwd b p) +
         2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 c (thetaFwd b p) -
         (dThetaFwd22 b p) ^ 2 * W22 c (thetaFwd b p))) p
    dsimp [H22, H23, H33]
    unfold planar22OfKilling planar23OfKilling planar33OfKilling at hp ⊢
    simp_rw [hH_chart c _ _ p]
    exact hp
  refine ⟨fun c p => planarOfKilling_halfTurn2 c H hH_ht p, fun c p => ?_, fun hzero => ?_⟩
  · obtain ⟨e0, e1, e2⟩ := hH_planar c p
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    rw [e0, e1, e2]
    unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
    rw [hg22, hg23, hg33, hgdet]
    field_simp [hΦ, hγq, hdet]
    unfold dThetaFwdDet; ring
  · have hH_zero : ∀ d e : Fin 3, H d e = 0 := by
      intro d e
      refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
      obtain ⟨e0, e1, e2⟩ := hH_planar c p
      obtain ⟨z0, z1, z2⟩ := hzero c p hp
      rw [hH_chart c d e p]
      dsimp only
      rw [← e0, ← e1, ← e2, z0, z1, z2]
      unfold killingChartOfPlanar; rw [SmoothSphereFn.zero_chart]; ring
    intro a d
    ext c q
    rw [hW_ch c a d q, SmoothSphereFn.zero_chart]
    let p := thetaInv b q
    have hpq : thetaFwd b p = q := thetaFwd_thetaInv hb q
    have hHp : H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0 := by
      dsimp [H22, H23, H33]
      simp [hH_zero, planar22OfKilling, planar23OfKilling, planar33OfKilling]
    obtain ⟨e0, e1, e2⟩ := hH_planar c p
    rw [hpq, hHp.1] at e0
    rw [hpq, hHp.2.1] at e1
    rw [hpq, hHp.2.2] at e2
    have hΦ : (thetaConfFactor b p)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (thetaConfFactor_pos b p))
    have m0 : (dThetaFwd11 b p) ^ 2 * W22 c q + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 c q -
        (dThetaFwd12 b p) ^ 2 * W22 c q = 0 := (mul_eq_zero.mp e0.symm).resolve_left hΦ
    have m1 : dThetaFwd11 b p * dThetaFwd12 b p * W22 c q +
        (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 c q -
        dThetaFwd12 b p * dThetaFwd22 b p * W22 c q = 0 := (mul_eq_zero.mp e1.symm).resolve_left hΦ
    have m2 : (dThetaFwd12 b p) ^ 2 * W22 c q + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 c q -
        (dThetaFwd22 b p) ^ 2 * W22 c q = 0 := (mul_eq_zero.mp e2.symm).resolve_left hΦ
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    have hdet2 : (dThetaFwdDet b p) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    have hw22 : W22 c q = 0 := by
      apply mul_left_cancel₀ hdet2
      rw [mul_zero]
      unfold dThetaFwdDet
      linear_combination
        ((dThetaFwd22 b p) ^ 2) * m0 -
        (2 * dThetaFwd22 b p * dThetaFwd12 b p) * m1 +
        ((dThetaFwd12 b p) ^ 2) * m2
    have hw23 : W23 c q = 0 := by
      apply mul_left_cancel₀ hdet2
      rw [mul_zero]
      unfold dThetaFwdDet
      linear_combination
        (-dThetaFwd12 b p * dThetaFwd22 b p) * m0 +
        (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * m1 -
        (dThetaFwd11 b p * dThetaFwd12 b p) * m2
    unfold killingChartOfPlanar
    dsimp only [W22, W23, W₀] at hw22 hw23 ⊢
    rw [hw22, hw23]; ring

lemma eq_zero_of_unifPullScalarSmooth_disk4_eq_zero (b : ℝ) (hb : |b| < 1)
    (g₀ : SmoothSphereFn)
    (hzero : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      ((2 : ℝ) • unifPullScalarSmooth b g₀).chart c p = 0) :
    g₀ = 0 := by
  have h1 : (2 : ℝ) • unifPullScalarSmooth b g₀ = 0 :=
    SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => by
      rw [hzero c p hp, SmoothSphereFn.zero_chart]
  ext c q
  let p := thetaInv b q
  have hev := congrFun (congrArg (fun g => g.chart c) h1) p
  simp only [unifPullScalarSmooth, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart,
    thetaPullSmooth_chart, SmoothSphereFn.zero_chart, p, thetaFwd_thetaInv hb q] at hev
  have hinv_c : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
  rw [hinv_c] at hev
  have hp_ne : (thetaConfFactor b p)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (thetaConfFactor_pos b p))
  have hrew : 2 * ((-1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ * (thetaConfFactor b p)⁻¹ * g₀.chart c q)) =
      -((thetaConfFactor b p)⁻¹ * ((thetaConfFactor b p)⁻¹ * g₀.chart c q)) := by ring
  rw [hrew, neg_eq_zero] at hev
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left hp_ne)).resolve_left hp_ne

/-- If `roundSpin2SynthSmooth f₁ f₂ = 0` for smooth representatives `(f₁, f₂)` of
`u₁, u₂ : SphereEvenL2H (r + 4)`, then `u₁ = 0 ∧ u₂ = 0`. -/
lemma eq_zero_of_roundSpin2SynthSmooth_eq_zero {r : ℕ}
    (u₁ u₂ : SphereEvenL2H (r + 4)) (f₁ f₂ : SmoothSphereFn)
    (hu₁ : u₁.1.1 = smoothToSphereH (r + 4) f₁)
    (hu₂ : u₂.1.1 = smoothToSphereH (r + 4) f₂)
    (hW0 : ∀ a d : Fin 3, roundSpin2SynthSmooth f₁ f₂ a d = 0) :
    u₁ = 0 ∧ u₂ = 0 := by
  have hW_H : roundSpin2SynthH (r + 2) (u₁.1.1, u₂.1.1) = 0 := by
    rw [hu₁, hu₂, roundSpin2SynthH_smooth (r + 2) f₁ f₂]
    ext a d
    simp [smoothToSym2KillingH, hW0 a d]
  have hb1 : biharmonicSpin2H r u₁.1.1 = 0 := by
    rw [← divDivKillingH_roundSpin2SynthH r u₁.1.1 u₂.1.1, hW_H, map_zero]
  have hb2 : biharmonicSpin2H r u₂.1.1 = 0 := by
    rw [← curlDivKillingH_roundSpin2SynthH r u₁.1.1 u₂.1.1, hW_H, map_zero]
  have hL1 : biharmonicSpin2L2CLM r u₁ = 0 :=
    Subtype.ext (Subtype.ext (by simpa [biharmonicSpin2L2CLM] using hb1))
  have hL2 : biharmonicSpin2L2CLM r u₂ = 0 :=
    Subtype.ext (Subtype.ext (by simpa [biharmonicSpin2L2CLM] using hb2))
  exact ⟨ker_biharmonicSpin2L2CLM r u₁ hL1, ker_biharmonicSpin2L2CLM r u₂ hL2⟩

private lemma pderiv4_one_comp_halfTurnPolar4 {f : Vec4 → ℝ} {p : Vec4}
    (hf : DifferentiableAt ℝ f (halfTurnPolar4 p)) :
    pderiv4 1 (fun w => f (halfTurnPolar4 w)) p = pderiv4 1 f (halfTurnPolar4 p) := by
  have hd_ht : DifferentiableAt ℝ halfTurnPolar4 p :=
    (contDiff_halfTurnPolar4 (r := (1 : WithTop ℕ∞))).differentiable one_ne_zero p
  have hshift : ∀ s : ℝ,
      halfTurnPolar4 (p + s • basisVec4 1) = halfTurnPolar4 p + s • basisVec4 1 := by
    intro s; ext m; fin_cases m <;> simp [halfTurnPolar4, basisVec4_apply]
  have hline : HasDerivAt (fun s : ℝ => f (halfTurnPolar4 (p + s • basisVec4 1)))
      (pderiv4 1 f (halfTurnPolar4 p)) 0 := by
    simp_rw [hshift]
    have hfd : HasFDerivAt f (fderiv ℝ f (halfTurnPolar4 p))
        (halfTurnPolar4 p + (0 : ℝ) • basisVec4 1) := by simpa using hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (halfTurnPolar4 p) 1 0)
  exact pderiv4_eq_of_hasDerivAt (hf.comp p hd_ht) hline

private lemma linStage_curv_halfTurn_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ))
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_sm : JetSmoothOn4 J)
    (hJ_eq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) J (halfTurnJetData4 J))
    {p : Vec4} (hp : p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) (hp0 : p 0 = 0) :
    let hp_pt := halfTurnPolar4 p
    (ricci4 (jetDoubleNullMetric4 J) p 1 2 = -ricci4 (jetDoubleNullMetric4 J) hp_pt 1 2 ∧
     ricci4 (jetDoubleNullMetric4 J) p 1 3 = -ricci4 (jetDoubleNullMetric4 J) hp_pt 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J) p 2 2 = ricci4 (jetDoubleNullMetric4 J) hp_pt 2 2 ∧
     ricci4 (jetDoubleNullMetric4 J) p 2 3 = ricci4 (jetDoubleNullMetric4 J) hp_pt 2 3 ∧
     ricci4 (jetDoubleNullMetric4 J) p 3 3 = ricci4 (jetDoubleNullMetric4 J) hp_pt 3 3) ∧
    (linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 1 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 1 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 1 2 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 1 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 1 3 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 2 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 3 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 2 2 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 2 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 2 3 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 2 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 3 3 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 3 3) ∧
    (pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 2) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 2) hp_pt ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 3) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 3) hp_pt ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 3 3) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 3 3) hp_pt) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_open : IsOpen Wc := isOpen_cylH4 _ _
  have hWc_sub : Wc ⊆ cylH4 0 2 := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun w hw => projH4_mem_cylH4.mpr hw
  obtain ⟨hU_open, hH_mem, hg_cd, hg_det, hg_symm⟩ :=
    unitKerrStage_domain_and_smooth b hb c J hJ_m hJ_0
  let U' := {y ∈ Wc ∩ jetDoubleNullDomain4 0 2 J |
    halfTurnPolar4 y ∈ jetDoubleNullDomain4 0 2 J}
  have hU'_open : IsOpen U' :=
    (hWc_open.inter hU_open).inter
      (hU_open.preimage (contDiff_halfTurnPolar4 (r := (1 : WithTop ℕ∞))).continuous)
  have hp_U' : p ∈ U' :=
    ⟨⟨hp, hH_mem p (hWc_sub hp) hp0⟩,
     hH_mem (halfTurnPolar4 p) (halfTurnPolar4_mem_cylH4.mpr (hWc_sub hp))
       (by simp [halfTurnPolar4, hp0])⟩
  have hpb₀ : ∀ y ∈ U',
      jetDoubleNullMetric4 J y =
        pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J) y := fun y hy => by
    rw [pullback_halfTurnPolar4_jetDoubleNullMetric4_eq]
    exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hWc_proj hJ_eq y hy.1.1
  have hpb₁ : ∀ y ∈ U',
      linJetMetric4 J δJ y =
        pullbackSym2_4 halfTurnPolar4 (linJetMetric4 J δJ) y := fun y hy => by
    rw [pullback_halfTurnPolar4_linJetMetric4_eq]
    have h1 := linJetMetric4_eq_on_of_jetDataEqOn4 hWc_proj J heq y hy.1.1
    have h2 : linJetMetric4 J (halfTurnJetData4 δJ) y =
        linJetMetric4 (halfTurnJetData4 J) (halfTurnJetData4 δJ) y := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
        hJ_eq (projH4 y) (hWc_proj y hy.1.1)
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    exact h1.trans h2
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h2le : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hg_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J z r s) (jetDoubleNullDomain4 0 2 J) :=
    fun r s => ((hg_cd r s).of_le h4le).mono fun _ hw => hw.1
  have hg'_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J z r s) U' :=
    fun r s => ((hg_cd r s).of_le h4le).mono fun _ hw => hw.1.2.1
  have hh_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J δJ z r s) (jetDoubleNullDomain4 0 2 J) :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm hδJ r s).of_le h4le).mono
      fun _ hw => hw.1
  have hh'_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J δJ z r s) U' :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm hδJ r s).of_le h4le).mono
      fun _ hw => hw.1.2.1
  have hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 halfTurnPolar4 y).det := fun y _ => by
    rw [det_jacobianMat4_halfTurnPolar4]; exact isUnit_one
  have hshift0 : ∀ y : Vec4, ∀ s : ℝ,
      halfTurnPolar4 (y + s • basisVec4 0) = halfTurnPolar4 y + s • basisVec4 0 := by
    intro y s; ext m; fin_cases m <;> simp [halfTurnPolar4, basisVec4_apply]
  have hric_pb : ∀ a d : Fin 4,
      ricci4 (jetDoubleNullMetric4 J) p a d =
        ∑ r : Fin 4, ∑ s : Fin 4,
          ricci4 (jetDoubleNullMetric4 J) (halfTurnPolar4 p) r s *
            jacobianMat4 halfTurnPolar4 p r a * jacobianMat4 halfTurnPolar4 p s d := by
    intro a d
    rw [(ricci4_and_pderiv4_eq_on_open hU'_open hpb₀).1 p hp_U' a d,
        ricci4_pullback_on hU'_open hU_open (fun _ hy => hy.2)
          (contDiff_halfTurnPolar4 (r := (3 : WithTop ℕ∞))).contDiffOn
          (fun r s => ((hg_cd r s).of_le h2le).mono fun _ hw => hw.1)
          hg_symm hp_U' (hJ_unit p hp_U') (isUnit_iff_ne_zero.mpr (hg_det _ hp_U'.2)) a d]
  have hlin_pb := fun a d : Fin 4 =>
    linRicci4_and_pderiv4_zero_pullback_on hU'_open hU_open (fun _ hy => hy.2)
      (contDiff_halfTurnPolar4 (r := (4 : WithTop ℕ∞))).contDiffOn
      hJ_unit hshift0
      (fun y _ _ _ => by simp only [jacobianMat4_halfTurnPolar4])
      hg_cd4 hh_cd4 hg'_cd4 hh'_cd4 hg_symm
      (fun z _ => isSymm_linJetMetric4 J δJ z)
      hg_det (fun y hy => hg_det y hy.1.2) hpb₀ hpb₁ hp_U' a d
  have hcontract : ∀ (R : Fin 4 → Fin 4 → ℝ),
      let S := fun a d : Fin 4 =>
        ∑ r : Fin 4, ∑ s : Fin 4,
          R r s * jacobianMat4 halfTurnPolar4 p r a * jacobianMat4 halfTurnPolar4 p s d
      S 0 1 = R 0 1 ∧ S 1 2 = -R 1 2 ∧ S 1 3 = -R 1 3 ∧ S 0 2 = -R 0 2 ∧ S 0 3 = -R 0 3 ∧
      S 2 2 = R 2 2 ∧ S 2 3 = R 2 3 ∧ S 3 3 = R 3 3 := by
    intro R S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [S]
       simp only [jacobianMat4_halfTurnPolar4 p, Fin.sum_univ_four, Fin.isValue,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
       ring)
  have hc_ric := hcontract (fun r s => ricci4 (jetDoubleNullMetric4 J) (halfTurnPolar4 p) r s)
  have hc_lin := hcontract (fun r s =>
    linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) (halfTurnPolar4 p) r s)
  have hc_d0 := hcontract (fun r s =>
    pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w r s) (halfTurnPolar4 p))
  exact ⟨⟨(hric_pb 1 2).trans hc_ric.2.1, (hric_pb 1 3).trans hc_ric.2.2.1,
          (hric_pb 2 2).trans hc_ric.2.2.2.2.2.1, (hric_pb 2 3).trans hc_ric.2.2.2.2.2.2.1,
          (hric_pb 3 3).trans hc_ric.2.2.2.2.2.2.2⟩,
         ⟨(hlin_pb 0 1).1.trans hc_lin.1, (hlin_pb 1 2).1.trans hc_lin.2.1,
          (hlin_pb 1 3).1.trans hc_lin.2.2.1, (hlin_pb 0 2).1.trans hc_lin.2.2.2.1,
          (hlin_pb 0 3).1.trans hc_lin.2.2.2.2.1, (hlin_pb 2 2).1.trans hc_lin.2.2.2.2.2.1,
          (hlin_pb 2 3).1.trans hc_lin.2.2.2.2.2.2.1, (hlin_pb 3 3).1.trans hc_lin.2.2.2.2.2.2.2⟩,
         ⟨(hlin_pb 2 2).2.trans hc_d0.2.2.2.2.2.1, (hlin_pb 2 3).2.trans hc_d0.2.2.2.2.2.2.1,
          (hlin_pb 3 3).2.trans hc_d0.2.2.2.2.2.2.2⟩⟩

private lemma linStage_deriv1_halfTurn_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ))
    {p : Vec4} (hp : p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) p =
      pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g22 p = pderiv4 1 δJ.g22 (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g23 p = pderiv4 1 δJ.g23 (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g33 p = pderiv4 1 δJ.g33 (halfTurnPolar4 p) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_open : IsOpen Wc := isOpen_cylH4 _ _
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  have hp_ht_cyl : halfTurnPolar4 p ∈ cylH4 0 2 :=
    halfTurnPolar4_mem_cylH4.mpr ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hbg_ht := ((unitKerrVacJet_compat b hb).1 c).2
  obtain ⟨h_Ω, h_22, h_23, h_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ
  obtain ⟨hbg_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  have hΩ_ne : ∀ u ∈ cylH4 0 2, (unitKerrVacJet b hb c).Ω₀ u ≠ 0 := fun u _ =>
    ne_of_gt (by
      dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
      exact collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 u))
  have hdiv_diff : DifferentiableAt ℝ (fun u => 2 * δJ.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u)
      (halfTurnPolar4 p) :=
    (((contDiffOn_const.mul h_Ω).div hbg_Ω hΩ_ne).contDiffAt
      (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd22 : DifferentiableAt ℝ δJ.g22 (halfTurnPolar4 p) :=
    (h_22.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd23 : DifferentiableAt ℝ δJ.g23 (halfTurnPolar4 p) :=
    (h_23.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd33 : DifferentiableAt ℝ δJ.g33 (halfTurnPolar4 p) :=
    (h_33.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hev_Ω : (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) =ᶠ[𝓝 p]
      (fun w => 2 * δJ.Ω₀ (halfTurnPolar4 w) / (unitKerrVacJet b hb c).Ω₀ (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw
    rw [(heq w hw).1, (hbg_ht w hw).1]; rfl
  have hev_22 : δJ.g22 =ᶠ[𝓝 p] (fun w => δJ.g22 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.1
  have hev_23 : δJ.g23 =ᶠ[𝓝 p] (fun w => δJ.g23 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.2.1
  have hev_33 : δJ.g33 =ᶠ[𝓝 p] (fun w => δJ.g33 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) p =
        pderiv4 1 (fun w => (fun u => 2 * δJ.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_Ω.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hdiv_diff)
  · have h1 : pderiv4 1 δJ.g22 p = pderiv4 1 (fun w => δJ.g22 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_22.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd22)
  · have h1 : pderiv4 1 δJ.g23 p = pderiv4 1 (fun w => δJ.g23 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_23.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd23)
  · have h1 : pderiv4 1 δJ.g33 p = pderiv4 1 (fun w => δJ.g33 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_33.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd33)

/-- `halfTurnPolar4` covariance of all 5 linearized collar stages on `cylH4 (1 / 2) (3 / 2)`. -/
lemma linStages_halfTurn_on (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ)) :
    let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
    JetDataEqOn4 Wc (linStage1Step μ_div b hb c δJ)
      (halfTurnJetData4 (linStage1Step μ_div b hb c δJ)) ∧
    (∀ z ∈ Wc, ∀ i : Fin 3,
      linStage2RHS b hb c δJ (halfTurnPolar4 z) i = linStage2RHS b hb c δJ z i) ∧
    JetDataEqOn4 Wc (linStage2Step b hb c δJ)
      (halfTurnJetData4 (linStage2Step b hb c δJ)) ∧
    JetDataEqOn4 Wc (linStage3Step b hb c δJ)
      (halfTurnJetData4 (linStage3Step b hb c δJ)) ∧
    JetDataEqOn4 Wc (linStage4Step b hb c δJ)
      (halfTurnJetData4 (linStage4Step b hb c δJ)) ∧
    (∀ z ∈ Wc, ∀ i : Fin 3,
      linStage5SymRHS b hb c δJ (halfTurnPolar4 z) i = linStage5SymRHS b hb c δJ z i) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun w hw => projH4_mem_cylH4.mpr hw
  have hbg_ht := ((unitKerrVacJet_compat b hb).1 c).2
  set J_bg := unitKerrVacJet b hb c with hJbg_def
  obtain ⟨_, h0_f, h1_f, h2_f, h3_f, h4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hbg_st0 : JetDataEqOn4 Wc J_bg.toStage0 (halfTurnJetData4 J_bg.toStage0) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl⟩
  have hbg_st1 : JetDataEqOn4 Wc J_bg.toStage1 (halfTurnJetData4 J_bg.toStage1) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4], rfl⟩
  have hbg_st2 : JetDataEqOn4 Wc J_bg.toStage2 (halfTurnJetData4 J_bg.toStage2) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, rfl,
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl⟩
  have hbg_st3 : JetDataEqOn4 Wc J_bg.toStage3 (halfTurnJetData4 J_bg.toStage3) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4], rfl⟩
  have hbg_st4 : JetDataEqOn4 Wc J_bg.toStage4 (halfTurnJetData4 J_bg.toStage4) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage4, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage4, halfTurnJetData4], rfl⟩
  have hRHS2 : ∀ z ∈ Wc, ∀ i : Fin 3,
      linStage2RHS b hb c δJ (halfTurnPolar4 z) i = linStage2RHS b hb c δJ z i := by
    intro z hz i
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hpp : projH4 p = p := projH4_idem z
    obtain ⟨hR1, hL1, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage1
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl h1_f hbg_st1 hp hp0
    obtain ⟨_, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, ek0, ek1, ek2, _⟩ := hbg_ht p hp
    obtain ⟨dΩ, _⟩ := heq p hp
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 ek0 ek1 ek2 dΩ
    unfold linStage2RHS linStage2Mat4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hpp]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tanPairA, tanPairB,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,
        eΩ, eg22, eg23, eg33, ek0, ek1, ek2, dΩ, d22, d23, d33,
        hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2,
        hL1.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2]
       try ring)
  refine ⟨?_, hRHS2, ?_, ?_, ?_, ?_⟩
  · -- Stage 1:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨hR0, hL0, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage0
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl h0_f hbg_st0 hp hp0
    obtain ⟨dΩ1, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, _⟩ := hbg_ht p hp
    obtain ⟨dΩ, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, _⟩ := heq z hz
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eb12 eb13 dΩ dg22 dg23 dg33
    refine ⟨dzΩ, dz22, dz23, dz33, ?_, ?_, rfl, rfl, rfl, rfl,
      by simp [linStage1Step, halfTurnJetData4], by simp [linStage1Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage1Step, halfTurnJetData4], by simp [linStage1Step, halfTurnJetData4], rfl⟩
    · unfold linStage1Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb12, eb13, dΩ, dg22, dg23, dg33,
          dΩ1, d22, d23, d33, hR0.1, hR0.2.1, hL0.2.1, hL0.2.2.1]
      ring
    · unfold linStage1Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb12, eb13, dΩ, dg22, dg23, dg33,
          dΩ1, d22, d23, d33, hR0.1, hR0.2.1, hL0.2.1, hL0.2.2.1]
      ring
  · -- Stage 2 step:
    intro z hz
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, ?_, ?_, ?_, rfl,
      by simp [linStage2Step, halfTurnJetData4], by simp [linStage2Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage2Step, halfTurnJetData4], by simp [linStage2Step, halfTurnJetData4], rfl⟩
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 0]
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 1]
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 2]
  · -- Stage 3 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨_, hL2, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage2
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl h2_f hbg_st2 hp hp0
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, ?_,
      by simp [linStage3Step, halfTurnJetData4], by simp [linStage3Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage3Step, halfTurnJetData4], by simp [linStage3Step, halfTurnJetData4], rfl⟩
    unfold linStage3Step halfTurnJetData4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hL2.1, zero_mul]
  · -- Stage 4 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨_, hL3, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage3
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl h3_f hbg_st3 hp hp0
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, eb22, eb23, _⟩ := hbg_ht p hp
    obtain ⟨_, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, _⟩ := heq z hz
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eb22 eb23 dg22 dg23 dg33
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, ?_, ?_,
      rfl, rfl, rfl, rfl,
      by simp [linStage4Step, halfTurnJetData4], by simp [linStage4Step, halfTurnJetData4], rfl⟩
    · unfold linStage4Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb22, eb23, dg22, dg23, dg33,
          hL3.2.2.2.1, hL3.2.2.2.2.1]
      ring
    · unfold linStage4Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb22, eb23, dg22, dg23, dg33,
          hL3.2.2.2.1, hL3.2.2.2.2.1]
      ring
  · -- Stage 5 RHS:
    intro z hz i
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hpp : projH4 p = p := projH4_idem z
    obtain ⟨_, _, hD4⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage4
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl h4_f hbg_st4 hp hp0
    obtain ⟨_, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, _, _, eh0, eh1, eh2, _⟩ := hbg_ht p hp
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eh0 eh1 eh2
    unfold linStage5SymRHS linStage2Mat4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hpp]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tanPairA, tanPairB,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,
        eΩ, eg22, eg23, eg33, eh0, eh1, eh2, d22, d23, d33,
        hD4.1, hD4.2.1, hD4.2.2]
       try ring)

/-- `halfTurn2` invariance on `stereoDisk2 4` of `kerrF2Sym2Pointwise`, `kerrF2OmegaPointwise`,
and `kerrF5Pointwise` on `halfTurn2`-even smooth inputs. -/
lemma kerrF2_and_kerrF5_halfTurn2_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {H22 H23 H33 ω_in : Pt2 → ℝ}
    (hH22_cd : ContDiff ℝ smoothOrder H22)
    (hH23_cd : ContDiff ℝ smoothOrder H23)
    (hH33_cd : ContDiff ℝ smoothOrder H33)
    (hω_cd : ContDiff ℝ smoothOrder ω_in)
    (hH22_ht : ∀ q : Pt2, H22 (halfTurn2 q) = H22 q)
    (hH23_ht : ∀ q : Pt2, H23 (halfTurn2 q) = H23 q)
    (hH33_ht : ∀ q : Pt2, H33 (halfTurn2 q) = H33 q)
    (hω_ht : ∀ q : Pt2, ω_in (halfTurn2 q) = ω_in q)
    {p : Pt2} (hp : p ∈ stereoDisk2 4) (i : Fin 3) :
    kerrF2Sym2Pointwise b hb c H22 H23 H33 i (halfTurn2 p) =
      kerrF2Sym2Pointwise b hb c H22 H23 H33 i p ∧
    kerrF2OmegaPointwise b hb c ω_in i (halfTurn2 p) =
      kerrF2OmegaPointwise b hb c ω_in i p ∧
    kerrF5Pointwise b hb c H22 H23 H33 i (halfTurn2 p) =
      kerrF5Pointwise b hb c H22 H23 H33 i p := by
  have hsl : slicePt4 (halfTurn2 p) = halfTurnPolar4 (slicePt4 p) := by
    ext m; fin_cases m <;> simp [slicePt4, halfTurn2, halfTurnPolar4]
  have hz : slicePt4 p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) :=
    (slicePt4_mem_cylH4_of_disk4 hp).2
  have hpt : ∀ z : Vec4, (-z 2, -z 3) = halfTurn2 (z 2, z 3) := fun _ => rfl
  have lift_sm : ∀ {f : Pt2 → ℝ}, ContDiff ℝ smoothOrder f →
      ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => f q.2) :=
    fun hf => hf.comp contDiff_snd
  -- 1. `kerrF2Sym2Pointwise`:
  have hJq0 : JetSmoothOn4 (qShearSym2InitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm hH22_cd) (lift_sm hH23_cd) (lift_sm hH33_cd)
  have heq_q0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (qShearSym2InitJet b H22 H23 H33)
      (halfTurnJetData4 (qShearSym2InitJet b H22 H23 H33)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [qShearSym2InitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hH22_ht, hH23_ht, hH33_ht]
  have hJq1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hJq0
  have heq_q1 := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJq0 heq_q0).1
  have hF2_sym := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJq1 heq_q1).2.1 (slicePt4 p) hz i
  -- 2. `kerrF2OmegaPointwise`:
  have hJo0 : JetSmoothOn4 (qShearOmegaInitJet b ω_in) :=
    jetFamilySmoothOn4_qShearOmega b (lift_sm hω_cd)
  have heq_o0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (qShearOmegaInitJet b ω_in)
      (halfTurnJetData4 (qShearOmegaInitJet b ω_in)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [qShearOmegaInitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hω_ht]
  have hJo1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hJo0
  have heq_o1 := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJo0 heq_o0).1
  have hF2_om := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJo1 heq_o1).2.1 (slicePt4 p) hz i
  -- 3. `kerrF5Pointwise`:
  have hJp0 : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm hH22_cd) (lift_sm hH23_cd) (lift_sm hH33_cd)
  have heq_p0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (pSubInitJet b H22 H23 H33)
      (halfTurnJetData4 (pSubInitJet b H22 H23 H33)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [pSubInitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hH22_ht, hH23_ht, hH33_ht]
  have hJp1 := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJp0
  have heq_p1 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp0 heq_p0).1
  have hJp2 := jetSmoothOn4_linStage2Step b hb c hJp1
  have heq_p2 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp1 heq_p1).2.2.1
  have hJp3 := jetSmoothOn4_linStage3Step b hb c hJp2
  have heq_p3 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp2 heq_p2).2.2.2.1
  have hJp4 := jetSmoothOn4_linStage4Step b hb c hJp3
  have heq_p4 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp3 heq_p3).2.2.2.2.1
  have hF5 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp4 heq_p4).2.2.2.2.2 (slicePt4 p) hz i
  unfold kerrF2Sym2Pointwise kerrF2OmegaPointwise kerrF5Pointwise
  rw [hsl]
  exact ⟨hF2_sym, hF2_om, hF5⟩

/-- Smooth pushforward `unifPushWeightedTracefreeSmooth` and `unifPushTraceSmooth`, and pointwise
extraction of `g_ℋ(b)`-tracefree / full vanishing on `stereoDisk2 4`. -/
lemma unifPush_vanishing_of_disk4_planar (k : ℕ) (b : ℝ) (hb : |b| < 1)
    (F : Sym2KillingL) (F22 F23 F33 : Bool → Pt2 → ℝ)
    (hF_disk : ∀ (c : Bool) (a d : Fin 3), ∀ p ∈ stereoDisk2 4,
      (F a d).chart c p = killingChartOfPlanar c (F22 c) (F23 c) (F33 c) a d p)
    (hF_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      F22 c (halfTurn2 p) = F22 c p ∧
      F23 c (halfTurn2 p) = F23 c p ∧
      F33 c (halfTurn2 p) = F33 c p)
    (hdiv : retractEvenL2CLM 0 (evenRetractCLM 0
      (divDivKillingH 0 (unifPushWeightedTracefreeCLM k b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)))) = 0)
    (hcurl : retractEvenL2CLM 0 (evenRetractCLM 0
      (curlDivKillingH 0 (unifPushWeightedTracefreeCLM k b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)))) = 0) :
    (∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      let tr := unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
        unitKerrHorInv33 b p * F33 c p
      F22 c p - (1 / 2 : ℝ) * tr * unitKerrHorG22 b p = 0 ∧
      F23 c p - (1 / 2 : ℝ) * tr * unitKerrHorG23 b p = 0 ∧
      F33 c p - (1 / 2 : ℝ) * tr * unitKerrHorG33 b p = 0) ∧
    (evenRetractCLM (0 + 2) (unifPushTraceCLM b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)) = 0 →
      ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        F22 c p = 0 ∧ F23 c p = 0 ∧ F33 c p = 0) := by
  have hpull_inj : ∀ {g₁ g₂ : SmoothSphereFn},
      thetaPullSmooth b g₁ = thetaPullSmooth b g₂ → g₁ = g₂ := by
    intro g₁ g₂ heq
    ext c q
    have h := congrFun (congrArg (fun g => g.chart c) heq) (thetaInv b q)
    simpa [thetaPullSmooth_chart, thetaFwd_thetaInv hb q] using h
  obtain ⟨S_pull, hSpull_def⟩ : ∃ S_pull : Fin 3 → Fin 3 → SmoothSphereFn,
      S_pull = fun a₂ d₂ =>
        ∑ d' : Fin 3, ∑ e' : Fin 3, unifTfOutWeight k b a₂ d₂ d' e' * F d' e' := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S : Sym2KillingL,
      S = fun a₂ d₂ =>
        SmoothSphereFn.compStereoMap (thetaInv b) (contDiff_thetaInv hb)
          (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb) (S_pull a₂ d₂) := ⟨_, rfl⟩
  have hpull_S : ∀ a₂ d₂ : Fin 3, thetaPullSmooth b (S a₂ d₂) = S_pull a₂ d₂ := by
    intro a₂ d₂; rw [hS_def]; ext c p
    change (S_pull a₂ d₂).chart c (thetaInv b (thetaFwd b p)) = (S_pull a₂ d₂).chart c p
    rw [thetaInv_thetaFwd hb]
  have hS_H : unifPushWeightedTracefreeCLM k b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F) =
      smoothToSym2KillingH (0 + 2) S := by
    ext a₂ d₂
    apply (thetaPullbackSphereEquiv b hb (0 + 2)).injective
    change thetaPullbackCLM b hb (0 + 2) _ = thetaPullbackCLM b hb (0 + 2) (smoothToSphereH (0 + 2) (S a₂ d₂))
    have hc := congrFun (congrArg DFunLike.coe
      (thetaPullback_proj_unifPushWeightedTracefreeCLM k b hb (0 + 2) a₂ d₂))
      (smoothToSym2KillingH (0 + 2) F)
    dsimp only [ContinuousLinearMap.comp_apply, projKillingMatCLM_apply] at hc
    rw [hc, thetaPullbackCLM_smooth]
    change _ = smoothToSphereH (0 + 2) (thetaPullSmooth b (S a₂ d₂))
    rw [hpull_S a₂ d₂, hSpull_def]
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply]
    have hlhs : (∑ d' : Fin 3, ∑ e' : Fin 3,
        mulSmoothCLM (unifTfOutWeight k b a₂ d₂ d' e') (0 + 2) (smoothToSym2KillingH (0 + 2) F d' e')) =
        ∑ d' : Fin 3, ∑ e' : Fin 3,
          smoothToSphereH (0 + 2) (unifTfOutWeight k b a₂ d₂ d' e' * F d' e') := by
      refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => ?_
      change mulSmoothCLM (unifTfOutWeight k b a₂ d₂ d' e') (0 + 2) (smoothToSphereH (0 + 2) (F d' e')) = _
      exact mulSmoothCLM_smooth _ 2 _
    rw [hlhs]
    change (∑ d' : Fin 3, ∑ e' : Fin 3, smoothToSphereHLM (0 + 2) _) = smoothToSphereHLM (0 + 2) _
    rw [map_sum]
    exact Finset.sum_congr rfl fun d' _ => (map_sum (smoothToSphereHLM (0 + 2)) _ _).symm
  have hSpull_disk : ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
      (S_pull a₂ d₂).chart c p =
        let K11 := dThetaFwdInv11 b p
        let K12 := dThetaFwdInv12 b p
        let K22 := dThetaFwdInv22 b p
        let P0 := K11 ^ 2 * F22 c p + 2 * K11 * K12 * F23 c p + K12 ^ 2 * F33 c p
        let P1 := K11 * K12 * F22 c p + (K11 * K22 + K12 ^ 2) * F23 c p + K12 * K22 * F33 c p
        let P2 := K12 ^ 2 * F22 c p + 2 * K12 * K22 * F23 c p + K22 ^ 2 * F33 c p
        (thetaConfFactor b p) ^ k *
          killingChartOfPlanar c
            (fun _ => (1 / 2 : ℝ) * (P0 - P2))
            (fun _ => P1)
            (fun _ => -(1 / 2 : ℝ) * (P0 - P2)) a₂ d₂ (thetaFwd b p) := by
    intro c a₂ d₂ p hp
    rw [hSpull_def]
    simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, hF_disk c _ _ p hp]
    exact sum_unifTfOutWeight_killingChartOfPlanar k b c (F22 c) (F23 c) (F33 c) a₂ d₂ p
  have hS_sym : ∀ a₂ d₂ : Fin 3, S a₂ d₂ = S d₂ a₂ := by
    intro a₂ d₂; apply hpull_inj
    rw [hpull_S, hpull_S]
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
    rw [hSpull_disk c a₂ d₂ p hp, hSpull_disk c d₂ a₂ p hp]
    unfold killingChartOfPlanar; ring
  have hS_tan : ∀ a₂ : Fin 3, ∑ d₂ : Fin 3, SmoothSphereFn.sphereOmega d₂ * S a₂ d₂ = 0 := by
    intro a₂; apply hpull_inj
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
    simp only [thetaPullSmooth_chart, SmoothSphereFn.zero_chart,
      SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart]
    have h1 : ∀ d₂ : Fin 3, (S a₂ d₂).chart c (thetaFwd b p) = (S_pull a₂ d₂).chart c p :=
      fun d₂ => congrFun (congrArg (fun g => g.chart c) (hpull_S a₂ d₂)) p
    simp_rw [h1, hSpull_disk c a₂ _ p hp]
    let q := thetaFwd b p
    have h1q : 1 + normSq2 q ≠ 0 := one_add_normSq2_ne_zero q
    cases c <;>
      (simp only [Fin.sum_univ_three, SmoothSphereFn.sphereOmega, poleSign,
        killingChartOfPlanar, killVecX, killVecY]
       apply eq_of_sub_eq_zero; field_simp [h1q]; unfold normSq2; ring)
  have hS_tr : ∑ a₂ : Fin 3, S a₂ a₂ = 0 := by
    apply hpull_inj
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
    simp only [thetaPullSmooth_chart, SmoothSphereFn.zero_chart, SmoothSphereFn.sum_chart]
    have h1 : ∀ a₂ : Fin 3, (S a₂ a₂).chart c (thetaFwd b p) = (S_pull a₂ a₂).chart c p :=
      fun a₂ => congrFun (congrArg (fun g => g.chart c) (hpull_S a₂ a₂)) p
    simp_rw [h1, hSpull_disk c _ _ p hp]
    let q := thetaFwd b p
    obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c q
    simp only [Fin.sum_univ_three, killingChartOfPlanar] at hXX hXY hYY ⊢
    linear_combination
      ((thetaConfFactor b p) ^ k * ((1 / 2 : ℝ) *
        ((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
         (dThetaFwdInv12 b p) ^ 2 * F33 c p -
         ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
          (dThetaFwdInv22 b p) ^ 2 * F33 c p)))) * (hXX.trans hYY.symm) +
      (2 * (thetaConfFactor b p) ^ k *
        (dThetaFwdInv11 b p * dThetaFwdInv12 b p * F22 c p +
         (dThetaFwdInv11 b p * dThetaFwdInv22 b p + (dThetaFwdInv12 b p) ^ 2) * F23 c p +
         dThetaFwdInv12 b p * dThetaFwdInv22 b p * F33 c p)) * hXY
  have hS_ht : ∀ a₂ d₂ : Fin 3, SmoothSphereFn.halfTurnLinear (S a₂ d₂) =
      (killHalfTurnSign a₂ * killHalfTurnSign d₂) • S a₂ d₂ := by
    intro a₂ d₂; apply hpull_inj
    have hcomm : thetaPullSmooth b (SmoothSphereFn.halfTurnLinear (S a₂ d₂)) =
        SmoothSphereFn.halfTurnLinear (S_pull a₂ d₂) := by
      rw [← halfTurnLinear_thetaPullSmooth, hpull_S]
    have hsm : thetaPullSmooth b ((killHalfTurnSign a₂ * killHalfTurnSign d₂) • S a₂ d₂) =
        (killHalfTurnSign a₂ * killHalfTurnSign d₂) • S_pull a₂ d₂ := by
      rw [← hpull_S]; ext c p; rfl
    rw [hcomm, hsm]
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
    have hp_ht : halfTurn2 p ∈ stereoDisk2 4 := by
      change normSq2 (halfTurn2 p) < 4
      have hn : normSq2 (halfTurn2 p) = normSq2 p := by unfold halfTurn2 normSq2; dsimp; ring
      rw [hn]; exact hp
    simp only [SmoothSphereFn.halfTurnLinear_chart, SmoothSphereFn.smul_chart]
    rw [hSpull_disk c a₂ d₂ (halfTurn2 p) hp_ht, hSpull_disk c a₂ d₂ p hp]
    obtain ⟨hd11, hd12, hd22⟩ := dThetaFwd_halfTurn2 b p
    have hdet : dThetaFwdDet b (halfTurn2 p) = dThetaFwdDet b p := by
      unfold dThetaFwdDet; rw [hd11, hd12, hd22]
    have hk11 : dThetaFwdInv11 b (halfTurn2 p) = dThetaFwdInv11 b p := by
      unfold dThetaFwdInv11; rw [hd22, hdet]
    have hk12 : dThetaFwdInv12 b (halfTurn2 p) = dThetaFwdInv12 b p := by
      unfold dThetaFwdInv12; rw [hd12, hdet]
    have hk22 : dThetaFwdInv22 b (halfTurn2 p) = dThetaFwdInv22 b p := by
      unfold dThetaFwdInv22; rw [hd11, hdet]
    obtain ⟨hf0, hf1, hf2⟩ := hF_ht c p hp
    dsimp only
    rw [thetaConfFactor_halfTurn2, thetaFwd_halfTurn2, hk11, hk12, hk22, hf0, hf1, hf2]
    rw [killingChartOfPlanar_halfTurn2 c _ _ _ a₂ d₂ (thetaFwd b p) rfl rfl rfl]
    ring
  rw [hS_H] at hdiv hcurl
  have hS_zero : ∀ a₂ d₂ : Fin 3, S a₂ d₂ = 0 :=
    eq_zero_of_retractEvenL2_divDiv_curlDiv_eq_zero S hS_sym hS_tan hS_tr hS_ht hdiv hcurl
  have hP_zero : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      let K11 := dThetaFwdInv11 b p
      let K12 := dThetaFwdInv12 b p
      let K22 := dThetaFwdInv22 b p
      (K11 ^ 2 * F22 c p + 2 * K11 * K12 * F23 c p + K12 ^ 2 * F33 c p) -
        (K12 ^ 2 * F22 c p + 2 * K12 * K22 * F23 c p + K22 ^ 2 * F33 c p) = 0 ∧
      K11 * K12 * F22 c p + (K11 * K22 + K12 ^ 2) * F23 c p + K12 * K22 * F33 c p = 0 := by
    intro c p hp
    have hSp0 : ∀ a₂ d₂ : Fin 3, (S_pull a₂ d₂).chart c p = 0 := fun a₂ d₂ => by
      rw [← hpull_S, hS_zero a₂ d₂]; rfl
    have hΦ : (thetaConfFactor b p) ^ k ≠ 0 :=
      pow_ne_zero k (ne_of_gt (thetaConfFactor_pos b p))
    have hkc : ∀ a₂ d₂ : Fin 3,
        killingChartOfPlanar c
          (fun _ => (1 / 2 : ℝ) *
            (((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
              (dThetaFwdInv12 b p) ^ 2 * F33 c p) -
             ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
              (dThetaFwdInv22 b p) ^ 2 * F33 c p)))
          (fun _ => dThetaFwdInv11 b p * dThetaFwdInv12 b p * F22 c p +
            (dThetaFwdInv11 b p * dThetaFwdInv22 b p + (dThetaFwdInv12 b p) ^ 2) * F23 c p +
            dThetaFwdInv12 b p * dThetaFwdInv22 b p * F33 c p)
          (fun _ => -(1 / 2 : ℝ) *
            (((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
              (dThetaFwdInv12 b p) ^ 2 * F33 c p) -
             ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
              (dThetaFwdInv22 b p) ^ 2 * F33 c p))) a₂ d₂ (thetaFwd b p) = 0 := fun a₂ d₂ => by
      have hev := (hSpull_disk c a₂ d₂ p hp).symm.trans (hSp0 a₂ d₂)
      exact (mul_eq_zero.mp hev).resolve_left hΦ
    have hp_inv := planarOfKilling_killingChartOfPlanar c
      (fun _ => (1 / 2 : ℝ) *
        (((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
          (dThetaFwdInv12 b p) ^ 2 * F33 c p) -
         ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
          (dThetaFwdInv22 b p) ^ 2 * F33 c p)))
      (fun _ => dThetaFwdInv11 b p * dThetaFwdInv12 b p * F22 c p +
        (dThetaFwdInv11 b p * dThetaFwdInv22 b p + (dThetaFwdInv12 b p) ^ 2) * F23 c p +
        dThetaFwdInv12 b p * dThetaFwdInv22 b p * F33 c p)
      (fun _ => -(1 / 2 : ℝ) *
        (((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
          (dThetaFwdInv12 b p) ^ 2 * F33 c p) -
         ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
          (dThetaFwdInv22 b p) ^ 2 * F33 c p))) (thetaFwd b p)
    have h01 := hp_inv.1
    have h02 := hp_inv.2.1
    unfold planar22OfKilling at h01
    unfold planar23OfKilling at h02
    simp only [hkc, mul_zero, Finset.sum_const_zero] at h01 h02
    exact ⟨by linarith, by linarith⟩
  have htf_vanish : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      let tr := unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
        unitKerrHorInv33 b p * F33 c p
      F22 c p - (1 / 2 : ℝ) * tr * unitKerrHorG22 b p = 0 ∧
      F23 c p - (1 / 2 : ℝ) * tr * unitKerrHorG23 b p = 0 ∧
      F33 c p - (1 / 2 : ℝ) * tr * unitKerrHorG33 b p = 0 := by
    intro c p hp
    obtain ⟨e_diff, e_off⟩ := hP_zero c p hp
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    have hdet2 : (dThetaFwdDet b p) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    dsimp only at e_diff e_off hg22 hg23 hg33 hgdet ⊢
    unfold dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22 at e_diff e_off
    have m_diff : ((dThetaFwd22 b p) ^ 2 - (dThetaFwd12 b p) ^ 2) * F22 c p +
        2 * (-dThetaFwd22 b p * dThetaFwd12 b p + dThetaFwd12 b p * dThetaFwd11 b p) * F23 c p +
        ((dThetaFwd12 b p) ^ 2 - (dThetaFwd11 b p) ^ 2) * F33 c p = 0 := by
      apply mul_left_cancel₀ (inv_ne_zero hdet2)
      rw [mul_zero]
      have h1 : ((dThetaFwdDet b p) ^ 2)⁻¹ *
          (((dThetaFwd22 b p) ^ 2 - (dThetaFwd12 b p) ^ 2) * F22 c p +
           2 * (-dThetaFwd22 b p * dThetaFwd12 b p + dThetaFwd12 b p * dThetaFwd11 b p) * F23 c p +
           ((dThetaFwd12 b p) ^ 2 - (dThetaFwd11 b p) ^ 2) * F33 c p) =
          ((dThetaFwd22 b p / dThetaFwdDet b p) ^ 2 * F22 c p +
           2 * (dThetaFwd22 b p / dThetaFwdDet b p) * (-dThetaFwd12 b p / dThetaFwdDet b p) * F23 c p +
           (-dThetaFwd12 b p / dThetaFwdDet b p) ^ 2 * F33 c p) -
          ((-dThetaFwd12 b p / dThetaFwdDet b p) ^ 2 * F22 c p +
           2 * (-dThetaFwd12 b p / dThetaFwdDet b p) * (dThetaFwd11 b p / dThetaFwdDet b p) * F23 c p +
           (dThetaFwd11 b p / dThetaFwdDet b p) ^ 2 * F33 c p) := by
        field_simp [hdet]; try ring
      rw [h1, e_diff]
    have m_off : (-dThetaFwd22 b p * dThetaFwd12 b p) * F22 c p +
        (dThetaFwd22 b p * dThetaFwd11 b p + (dThetaFwd12 b p) ^ 2) * F23 c p +
        (-dThetaFwd12 b p * dThetaFwd11 b p) * F33 c p = 0 := by
      apply mul_left_cancel₀ (inv_ne_zero hdet2)
      rw [mul_zero]
      have h1 : ((dThetaFwdDet b p) ^ 2)⁻¹ *
          ((-dThetaFwd22 b p * dThetaFwd12 b p) * F22 c p +
           (dThetaFwd22 b p * dThetaFwd11 b p + (dThetaFwd12 b p) ^ 2) * F23 c p +
           (-dThetaFwd12 b p * dThetaFwd11 b p) * F33 c p) =
          (dThetaFwd22 b p / dThetaFwdDet b p) * (-dThetaFwd12 b p / dThetaFwdDet b p) * F22 c p +
          ((dThetaFwd22 b p / dThetaFwdDet b p) * (dThetaFwd11 b p / dThetaFwdDet b p) +
           (-dThetaFwd12 b p / dThetaFwdDet b p) ^ 2) * F23 c p +
          (-dThetaFwd12 b p / dThetaFwdDet b p) * (dThetaFwd11 b p / dThetaFwdDet b p) * F33 c p := by
        field_simp [hdet]; try ring
      rw [h1, e_off]
    set D11 := dThetaFwd11 b p
    set D12 := dThetaFwd12 b p
    set D22 := dThetaFwd22 b p
    have hdet_eq : dThetaFwdDet b p = D11 * D22 - D12 ^ 2 := rfl
    have htr_eq : unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
        unitKerrHorInv33 b p * F33 c p =
        ((thetaConfFactor b p * ((4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2)) *
          (dThetaFwdDet b p) ^ 2)⁻¹ *
        ((D12 ^ 2 + D22 ^ 2) * F22 c p - 2 * D12 * (D11 + D22) * F23 c p +
          (D11 ^ 2 + D12 ^ 2) * F33 c p) := by
      unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
      rw [hg22, hg23, hg33, hgdet]
      apply eq_of_sub_eq_zero; field_simp [hΦ, hγq, hdet]; ring
    rw [htr_eq, hg22, hg23, hg33]
    refine ⟨?_, ?_, ?_⟩
    · apply eq_of_sub_eq_zero; field_simp [hΦ, hγq, hdet]
      rw [hdet_eq]
      linear_combination
        ((D11 ^ 2 - D12 ^ 2)) * m_diff + (4 * D11 * D12) * m_off
    · apply eq_of_sub_eq_zero; field_simp [hΦ, hγq, hdet]
      rw [hdet_eq]
      linear_combination
        (D12 * (D11 - D22)) * m_diff + (2 * (D11 * D22 + D12 ^ 2)) * m_off
    · apply eq_of_sub_eq_zero; field_simp [hΦ, hγq, hdet]
      rw [hdet_eq]
      linear_combination
        ((D12 ^ 2 - D22 ^ 2)) * m_diff + (4 * D12 * D22) * m_off
  refine ⟨htf_vanish, fun htr_ret c p hp => ?_⟩
  obtain ⟨Tr_pull, hTrpull_def⟩ : ∃ Tr_pull : SmoothSphereFn,
      Tr_pull = (thetaConfSmooth b) ^ 3 *
        ∑ a : Fin 3, ∑ d : Fin 3, kerrHorTraceCoeffSmooth b a d * F a d := ⟨_, rfl⟩
  obtain ⟨Tr, hTr_def⟩ : ∃ Tr : SmoothSphereFn,
      Tr = SmoothSphereFn.compStereoMap (thetaInv b) (contDiff_thetaInv hb)
        (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb) Tr_pull := ⟨_, rfl⟩
  have hpull_Tr : thetaPullSmooth b Tr = Tr_pull := by
    rw [hTr_def]; ext c' p'
    change Tr_pull.chart c' (thetaInv b (thetaFwd b p')) = Tr_pull.chart c' p'
    rw [thetaInv_thetaFwd hb]
  have hTr_H : unifPushTraceCLM b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F) = smoothToSphereH (0 + 2) Tr := by
    apply (thetaPullbackSphereEquiv b hb (0 + 2)).injective
    change thetaPullbackCLM b hb (0 + 2) _ = thetaPullbackCLM b hb (0 + 2) (smoothToSphereH (0 + 2) Tr)
    unfold unifPushTraceCLM
    simp only [ContinuousLinearMap.comp_apply]
    have hc := congrFun (congrArg DFunLike.coe
      (thetaPullbackCLM_comp_thetaPushforwardCLM b hb (0 + 2)))
      (mulSmoothCLM ((thetaConfSmooth b) ^ 3) (0 + 2) (kerrHorTraceCLM b (0 + 2) (smoothToSym2KillingH (0 + 2) F)))
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
    rw [hc, thetaPullbackCLM_smooth]
    change _ = smoothToSphereH (0 + 2) (thetaPullSmooth b Tr)
    rw [hpull_Tr, hTrpull_def]
    unfold kerrHorTraceCLM
    have hsum_sm : (∑ a : Fin 3, ∑ d : Fin 3,
        (mulSmoothCLM (kerrHorTraceCoeffSmooth b a d) (0 + 2)).comp (projKillingMatCLM (0 + 2) a d))
          (smoothToSym2KillingH (0 + 2) F) =
        smoothToSphereH (0 + 2) (∑ a : Fin 3, ∑ d : Fin 3, kerrHorTraceCoeffSmooth b a d * F a d) := by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply]
      have hl : (∑ a : Fin 3, ∑ d : Fin 3,
          mulSmoothCLM (kerrHorTraceCoeffSmooth b a d) (0 + 2) (smoothToSym2KillingH (0 + 2) F a d)) =
          ∑ a : Fin 3, ∑ d : Fin 3,
            smoothToSphereH (0 + 2) (kerrHorTraceCoeffSmooth b a d * F a d) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        change mulSmoothCLM _ (0 + 2) (smoothToSphereH (0 + 2) (F a d)) = _
        exact mulSmoothCLM_smooth _ 2 _
      rw [hl]
      change (∑ a : Fin 3, ∑ d : Fin 3, smoothToSphereHLM (0 + 2) _) = smoothToSphereHLM (0 + 2) _
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => (map_sum (smoothToSphereHLM (0 + 2)) _ _).symm
    rw [hsum_sm, mulSmoothCLM_smooth]
  have hTrpull_disk : ∀ (c' : Bool), ∀ q ∈ stereoDisk2 4,
      Tr_pull.chart c' q =
        (thetaConfFactor b q) ^ 3 *
          (unitKerrHorInv22 b q * F22 c' q + 2 * unitKerrHorInv23 b q * F23 c' q +
           unitKerrHorInv33 b q * F33 c' q) := by
    intro c' q hq
    rw [hTrpull_def]
    rw [SmoothSphereFn.mul_chart, thetaConfSmooth_pow_chart, SmoothSphereFn.sum_chart]
    simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, hF_disk c' _ _ q hq]
    congr 1
    exact kerrHorTrace_killingChartOfPlanar b c' (F22 c') (F23 c') (F33 c') q
  have hTr_ev : SmoothSphereFn.halfTurnLinear Tr = Tr := by
    apply hpull_inj
    have hcomm : thetaPullSmooth b (SmoothSphereFn.halfTurnLinear Tr) =
        SmoothSphereFn.halfTurnLinear Tr_pull := by
      rw [← halfTurnLinear_thetaPullSmooth, hpull_Tr]
    rw [hcomm, hpull_Tr]
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c' q hq => ?_
    have hq_ht : halfTurn2 q ∈ stereoDisk2 4 := by
      change normSq2 (halfTurn2 q) < 4
      have hn : normSq2 (halfTurn2 q) = normSq2 q := by unfold halfTurn2 normSq2; dsimp; ring
      rw [hn]; exact hq
    rw [SmoothSphereFn.halfTurnLinear_chart, hTrpull_disk c' (halfTurn2 q) hq_ht,
        hTrpull_disk c' q hq]
    obtain ⟨hf0, hf1, hf2⟩ := hF_ht c' q hq
    have hn : normSq2 (halfTurn2 q) = normSq2 q := by unfold halfTurn2 normSq2; dsimp; ring
    have hw : unitKerrW b (halfTurn2 q) = unitKerrW b q := by
      unfold unitKerrW; rw [hn]
    have hinv_ht :
        unitKerrHorInv22 b (halfTurn2 q) = unitKerrHorInv22 b q ∧
        unitKerrHorInv23 b (halfTurn2 q) = unitKerrHorInv23 b q ∧
        unitKerrHorInv33 b (halfTurn2 q) = unitKerrHorInv33 b q := by
      unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
        unitKerrHorG22 unitKerrHorG23 unitKerrHorG33 unitKerrHorDet
        unitKerrHorA0 unitKerrHorB0
      rw [hn, hw]; dsimp [halfTurn2]
      exact ⟨by ring, by ring, by ring⟩
    rw [thetaConfFactor_halfTurn2, hinv_ht.1, hinv_ht.2.1, hinv_ht.2.2, hf0, hf1, hf2]
  rw [hTr_H] at htr_ret
  have hTr_zero : Tr = 0 := eq_zero_of_evenRetract_smooth hTr_ev htr_ret
  have hTrp_zero : Tr_pull.chart c p = 0 := by
    rw [← hpull_Tr, hTr_zero]; rfl
  rw [hTrpull_disk c p hp] at hTrp_zero
  have hΦ3 : (thetaConfFactor b p) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt (thetaConfFactor_pos b p))
  have htr0 : unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
      unitKerrHorInv33 b p * F33 c p = 0 :=
    (mul_eq_zero.mp hTrp_zero).resolve_left hΦ3
  obtain ⟨e0, e1, e2⟩ := htf_vanish c p hp
  rw [htr0, mul_zero, zero_mul, sub_zero] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

set_option backward.isDefEq.respectTransparency true in
private lemma subextremalPSubCLM_apply_eq_zero (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (y : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (V : Sym2KillingH (s + 2))
    (hV : kerrF5CLM b hb (s + 2) (unifPullSym2CLM b hb (s + 6)
      (roundSpin2SynthH (s + 6) (y.1.1.1, y.2.1.1))) = V)
    (hy : subextremalPSubCLM b hb s y = 0) :
    retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 ∧
    retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 := by
  let Dom := SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)
  obtain ⟨fst_u1, hfu1⟩ : ∃ fst_u1 : Dom →L[ℝ] SphereH (s + 8),
      fst_u1 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)) := ⟨_, rfl⟩
  obtain ⟨snd_u2, hfu2⟩ : ∃ snd_u2 : Dom →L[ℝ] SphereH (s + 8),
      snd_u2 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)) := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : Dom →L[ℝ] Sym2KillingH (s + 6),
      W0 = (roundSpin2SynthH (s + 6)).comp (fst_u1.prod snd_u2) := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2 : Dom →L[ℝ] Sym2KillingH (s + 6),
      H2 = (unifPullSym2CLM b hb (s + 6)).comp W0 := ⟨_, rfl⟩
  obtain ⟨F5, hF5⟩ : ∃ F5 : Dom →L[ℝ] Sym2KillingH (s + 2),
      F5 = (kerrF5CLM b hb (s + 2)).comp H2 := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S5 : Dom →L[ℝ] Sym2KillingH (s + 2),
      S5 = (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp F5 := ⟨_, rfl⟩
  obtain ⟨projL2_s, hproj_s⟩ : ∃ projL2_s : SphereH s →L[ℝ] SphereEvenL2H s,
      projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s) := ⟨_, rfl⟩
  have hP : subextremalPSubCLM b hb s =
      (((1 / 2 : ℝ) • (projL2_s.comp ((divDivKillingH s).comp S5))).prod
       ((-1 / 2 : ℝ) • (projL2_s.comp ((curlDivKillingH s).comp S5)))) := by
    unfold subextremalPSubCLM; dsimp only
    rw [← hfu1, ← hfu2, ← hW0, ← hH2, ← hF5, ← hS5, ← hproj_s]
  rw [hP] at hy
  have hy1 := congrArg Prod.fst hy
  have hy2 := congrArg Prod.snd hy
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, Prod.fst_zero, Prod.snd_zero] at hy1 hy2
  have h1 := (smul_eq_zero.mp hy1).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have h2 := (smul_eq_zero.mp hy2).resolve_left (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hS5_y : S5 y = unifPushWeightedTracefreeCLM 3 b hb (s + 2) V := by
    have eu1 : fst_u1 y = y.1.1.1 := by rw [hfu1]; rfl
    have eu2 : snd_u2 y = y.2.1.1 := by rw [hfu2]; rfl
    have e_pair : (fst_u1.prod snd_u2) y = (y.1.1.1, y.2.1.1) := Prod.ext eu1 eu2
    have eW0 : W0 y = roundSpin2SynthH (s + 6) (y.1.1.1, y.2.1.1) :=
      (congrFun (congrArg DFunLike.coe hW0) y).trans (congrArg (roundSpin2SynthH (s + 6)) e_pair)
    have eH2 : H2 y = unifPullSym2CLM b hb (s + 6) (roundSpin2SynthH (s + 6) (y.1.1.1, y.2.1.1)) :=
      (congrFun (congrArg DFunLike.coe hH2) y).trans (congrArg (unifPullSym2CLM b hb (s + 6)) eW0)
    have eF5 : F5 y = V :=
      ((congrFun (congrArg DFunLike.coe hF5) y).trans (congrArg (kerrF5CLM b hb (s + 2)) eH2)).trans hV
    exact (congrFun (congrArg DFunLike.coe hS5) y).trans
      (congrArg (unifPushWeightedTracefreeCLM 3 b hb (s + 2)) eF5)
  have hp_y : ∀ z : SphereH s, projL2_s z = retractEvenL2CLM s (evenRetractCLM s z) :=
    fun z => congrFun (congrArg DFunLike.coe hproj_s) z
  have g1 : retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 :=
    ((congrArg (fun u => retractEvenL2CLM s (evenRetractCLM s (divDivKillingH s u))) hS5_y.symm).trans
      (hp_y (divDivKillingH s (S5 y))).symm).trans h1
  have g2 : retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 :=
    ((congrArg (fun u => retractEvenL2CLM s (evenRetractCLM s (curlDivKillingH s u))) hS5_y.symm).trans
      (hp_y (curlDivKillingH s (S5 y))).symm).trans h2
  exact ⟨g1, g2⟩

set_option backward.isDefEq.respectTransparency true in
private lemma subextremalQShearCLM_apply_eq_zero (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (y : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (V : Sym2KillingH (s + 2))
    (hV : kerrF2Sym2CLM b hb (s + 2)
        (unifPullSym2CLM b hb (s + 4) (roundSpin2SynthH (s + 4) (y.1.1.1.1, y.1.2.1.1))) +
      kerrF2OmegaCLM b hb (s + 2) ((2 : ℝ) • unifPullScalarCLM b hb (s + 4) y.2.1) = V)
    (hy : subextremalQShearCLM b hb s y = 0) :
    retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 ∧
    retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 ∧
    evenRetractCLM (s + 2) (unifPushTraceCLM b hb (s + 2) V) = 0 := by
  let Dom := (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)
  obtain ⟨fst_u1, hfu1⟩ : ∃ fst_u1 : Dom →L[ℝ] SphereH (s + 6),
      fst_u1 = (SphereEvenSubmodule (s + 6)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) := ⟨_, rfl⟩
  obtain ⟨snd_u2, hfu2⟩ : ∃ snd_u2 : Dom →L[ℝ] SphereH (s + 6),
      snd_u2 = (SphereEvenSubmodule (s + 6)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) := ⟨_, rfl⟩
  obtain ⟨trd_G, htrd⟩ : ∃ trd_G : Dom →L[ℝ] SphereH (s + 4),
      trd_G = (SphereEvenSubmodule (s + 4)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _) := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : Dom →L[ℝ] Sym2KillingH (s + 4),
      W0 = (roundSpin2SynthH (s + 4)).comp (fst_u1.prod snd_u2) := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1 : Dom →L[ℝ] Sym2KillingH (s + 4),
      H1 = (unifPullSym2CLM b hb (s + 4)).comp W0 := ⟨_, rfl⟩
  obtain ⟨om_in, hom⟩ : ∃ om_in : Dom →L[ℝ] SphereH (s + 4),
      om_in = (2 : ℝ) • ((unifPullScalarCLM b hb (s + 4)).comp trd_G) := ⟨_, rfl⟩
  obtain ⟨F2_tot, hF2⟩ : ∃ F2_tot : Dom →L[ℝ] Sym2KillingH (s + 2),
      F2_tot = (kerrF2Sym2CLM b hb (s + 2)).comp H1 + (kerrF2OmegaCLM b hb (s + 2)).comp om_in := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : Dom →L[ℝ] Sym2KillingH (s + 2),
      S2 = (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp F2_tot := ⟨_, rfl⟩
  obtain ⟨projL2_s, hproj_s⟩ : ∃ projL2_s : SphereH s →L[ℝ] SphereEvenL2H s,
      projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s) := ⟨_, rfl⟩
  have hQ : subextremalQShearCLM b hb s =
      ((((-1 / 2 : ℝ) • (projL2_s.comp ((divDivKillingH s).comp S2))).prod
        ((-1 / 2 : ℝ) • (projL2_s.comp ((curlDivKillingH s).comp S2)))).prod
       ((-1 / 2 : ℝ) • ((evenRetractCLM (s + 2)).comp
         ((unifPushTraceCLM b hb (s + 2)).comp F2_tot)))) := by
    unfold subextremalQShearCLM; dsimp only
    rw [← hfu1, ← hfu2, ← htrd, ← hW0, ← hH1, ← hom, ← hF2, ← hS2, ← hproj_s]
  rw [hQ] at hy
  have hy1 := congrArg (fun z => z.1.1) hy
  have hy2 := congrArg (fun z => z.1.2) hy
  have hy3 := congrArg Prod.snd hy
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, Prod.fst_zero, Prod.snd_zero] at hy1 hy2 hy3
  have h1 := (smul_eq_zero.mp hy1).resolve_left (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h2 := (smul_eq_zero.mp hy2).resolve_left (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h3 := (smul_eq_zero.mp hy3).resolve_left (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hF2_y : F2_tot y = V := by
    have eu1 : fst_u1 y = y.1.1.1.1 := by rw [hfu1]; rfl
    have eu2 : snd_u2 y = y.1.2.1.1 := by rw [hfu2]; rfl
    have etrd : trd_G y = y.2.1 := by rw [htrd]; rfl
    have e_pair : (fst_u1.prod snd_u2) y = (y.1.1.1.1, y.1.2.1.1) := Prod.ext eu1 eu2
    have eW0 : W0 y = roundSpin2SynthH (s + 4) (y.1.1.1.1, y.1.2.1.1) :=
      (congrFun (congrArg DFunLike.coe hW0) y).trans (congrArg (roundSpin2SynthH (s + 4)) e_pair)
    have eH1 : H1 y = unifPullSym2CLM b hb (s + 4) (roundSpin2SynthH (s + 4) (y.1.1.1.1, y.1.2.1.1)) :=
      (congrFun (congrArg DFunLike.coe hH1) y).trans (congrArg (unifPullSym2CLM b hb (s + 4)) eW0)
    have eom : om_in y = (2 : ℝ) • unifPullScalarCLM b hb (s + 4) y.2.1 :=
      (congrFun (congrArg DFunLike.coe hom) y).trans
        (congrArg (fun u => (2 : ℝ) • unifPullScalarCLM b hb (s + 4) u) etrd)
    have eF2 : F2_tot y = kerrF2Sym2CLM b hb (s + 2) (H1 y) + kerrF2OmegaCLM b hb (s + 2) (om_in y) :=
      congrFun (congrArg DFunLike.coe hF2) y
    exact (eF2.trans (congrArg₂ (· + ·)
      (congrArg (kerrF2Sym2CLM b hb (s + 2)) eH1)
      (congrArg (kerrF2OmegaCLM b hb (s + 2)) eom))).trans hV
  have hS2_y : S2 y = unifPushWeightedTracefreeCLM 2 b hb (s + 2) V :=
    (congrFun (congrArg DFunLike.coe hS2) y).trans
      (congrArg (unifPushWeightedTracefreeCLM 2 b hb (s + 2)) hF2_y)
  have hp_y : ∀ z : SphereH s, projL2_s z = retractEvenL2CLM s (evenRetractCLM s z) :=
    fun z => congrFun (congrArg DFunLike.coe hproj_s) z
  have g1 : retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 :=
    ((congrArg (fun u => retractEvenL2CLM s (evenRetractCLM s (divDivKillingH s u))) hS2_y.symm).trans
      (hp_y (divDivKillingH s (S2 y))).symm).trans h1
  have g2 : retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 :=
    ((congrArg (fun u => retractEvenL2CLM s (evenRetractCLM s (curlDivKillingH s u))) hS2_y.symm).trans
      (hp_y (curlDivKillingH s (S2 y))).symm).trans h2
  have g3 : evenRetractCLM (s + 2) (unifPushTraceCLM b hb (s + 2) V) = 0 :=
    (congrArg (fun u => evenRetractCLM (s + 2) (unifPushTraceCLM b hb (s + 2) u)) hF2_y.symm).trans h3
  exact ⟨g1, g2, g3⟩

set_option backward.isDefEq.respectTransparency true in
/-- **Complete Smooth Pointwise Horizon Reduction of `ker (subextremalPSubCLM)`**:
Every `x ∈ ker (subextremalPSubCLM b hb s)` arises from smooth `R_π`-even potentials `f₁, f₂`
(`⊥ {1, ω₂}`) whose `g_ℋ(b)`-tracefree horizon tensor `H₂ = unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)`
satisfies the pointwise tracefree `kerrF5Pointwise` equation on `stereoDisk2 4` in both charts
`c ∈ {true, false}`; and vanishing of `H₂`'s planar components on `stereoDisk2 4` implies `x = 0`. -/
theorem ker_subextremalPSubCLM_pointwise (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (hx : subextremalPSubCLM b hb s x = 0) :
    ∃ (f₁ f₂ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1 = smoothToSphereH (s + 8) f₁ ∧
      x.2.1.1 = smoothToSphereH (s + 8) f₂ ∧
      let H₂ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let H22 := fun c => planar22OfKilling c (fun a d => (H₂ a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (H₂ a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (H₂ a d).chart c)
      (∀ (c : Bool) (p : Pt2),
        H22 c (halfTurn2 p) = H22 c p ∧
        H23 c (halfTurn2 p) = H23 c p ∧
        H33 c (halfTurn2 p) = H33 c p) ∧
      (∀ (c : Bool) (p : Pt2),
        unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
          unitKerrHorInv33 b p * H33 c p = 0) ∧
      (∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        let F0 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p
        let F1 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p
        let F2 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p
        let tr := unitKerrHorInv22 b p * F0 + 2 * unitKerrHorInv23 b p * F1 +
          unitKerrHorInv33 b p * F2
        F0 - (1 / 2 : ℝ) * tr * unitKerrHorG22 b p = 0 ∧
        F1 - (1 / 2 : ℝ) * tr * unitKerrHorG23 b p = 0 ∧
        F2 - (1 / 2 : ℝ) * tr * unitKerrHorG33 b p = 0) ∧
      ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0) → x = 0) := by
  obtain ⟨f₁, f₂, x₀, hf₁, hf₂, ho1, hw1, ho2, hw2, hx1, hx2, hx0_1, hx0_2, hx0⟩ :=
    exists_smooth_of_ker_subextremalPSubCLM b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  let H₂ := unifPullSym2Smooth b W₀
  let H22 := fun c => planar22OfKilling c (fun a d => (H₂ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₂ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₂ a d).chart c)
  obtain ⟨hH_ht, hH_tr, hH_inj⟩ :=
    planar_unifPullSym2Smooth_tracefree_and_inj b hb f₁ f₂ hf₁ hf₂
  obtain ⟨F5, hF5_eq, hF5_ch⟩ := (kerrLiftedCLMs_smooth_eval b hb).2.2 (0 + 2) H₂
  have hH_cd : ∀ c : Bool,
      ContDiff ℝ smoothOrder (H22 c) ∧
      ContDiff ℝ smoothOrder (H23 c) ∧
      ContDiff ℝ smoothOrder (H33 c) := fun c => by
    have hcd := fun a d => (H₂ a d).smooth c
    have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    refine ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
  have hF5_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p ∧
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p ∧
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := fun c p hp =>
    ⟨(kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 0).2.2,
     (kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 1).2.2,
     (kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 2).2.2⟩
  have hF5_V :
      kerrF5CLM b hb (0 + 2) (unifPullSym2CLM b hb (0 + 6)
        (roundSpin2SynthH (0 + 6) (x₀.1.1.1, x₀.2.1.1))) =
      smoothToSym2KillingH (0 + 2) F5 := by
    have e1 : x₀.1.1.1 = smoothToSphereH ((0 + 6) + 2) f₁ := hx0_1
    have e2 : x₀.2.1.1 = smoothToSphereH ((0 + 6) + 2) f₂ := hx0_2
    have e3 : smoothToSym2KillingH (0 + 6) H₂ = smoothToSym2KillingH ((0 + 2) + 4) H₂ := rfl
    rw [e1, e2, roundSpin2SynthH_smooth (0 + 6) f₁ f₂,
        unifPullSym2CLM_smooth b hb (0 + 6) W₀, e3, hF5_eq]
  obtain ⟨hdiv0, hcurl0⟩ :=
    subextremalPSubCLM_apply_eq_zero b hb 0 x₀ (smoothToSym2KillingH (0 + 2) F5) hF5_V hx0
  have hpt := (unifPush_vanishing_of_disk4_planar 3 b hb F5
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2)
    hF5_ch hF5_ht hdiv0 hcurl0).1
  refine ⟨f₁, f₂, hf₁, hf₂, ho1, hw1, ho2, hw2, hx1, hx2, hH_ht, hH_tr, hpt, fun hH0 => ?_⟩
  obtain ⟨hu1, hu2⟩ := eq_zero_of_roundSpin2SynthSmooth_eq_zero (r := s + 4)
    x.1 x.2 f₁ f₂ hx1 hx2 (hH_inj hH0)
  exact Prod.ext hu1 hu2

set_option backward.isDefEq.respectTransparency true in
/-- **Complete Smooth Pointwise Horizon Reduction of `ker (subextremalQShearCLM)`**:
Every `x ∈ ker (subextremalQShearCLM b hb s)` arises from smooth `R_π`-even potentials `f₁, f₂, g₀`
(`f₁, f₂ ⊥ {1, ω₂}`) whose `g_ℋ(b)`-tracefree horizon tensor `H₁` and lapse scalar `ω_in` satisfy
`kerrF2Sym2Pointwise + kerrF2OmegaPointwise = 0` on `stereoDisk2 4` in both charts `c ∈ {true, false}`;
and vanishing of `H₁` and `ω_in` on `stereoDisk2 4` implies `x = 0`. -/
theorem ker_subextremalQShearCLM_pointwise (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (hx : subextremalQShearCLM b hb s x = 0) :
    ∃ (f₁ f₂ g₀ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      SmoothSphereFn.halfTurnLinear g₀ = g₀ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1.1 = smoothToSphereH (s + 6) f₁ ∧
      x.1.2.1.1 = smoothToSphereH (s + 6) f₂ ∧
      x.2.1 = smoothToSphereH (s + 4) g₀ ∧
      let H₁ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
      let H22 := fun c => planar22OfKilling c (fun a d => (H₁ a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (H₁ a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (H₁ a d).chart c)
      (∀ (c : Bool) (p : Pt2),
        H22 c (halfTurn2 p) = H22 c p ∧
        H23 c (halfTurn2 p) = H23 c p ∧
        H33 c (halfTurn2 p) = H33 c p ∧
        ω_in.chart c (halfTurn2 p) = ω_in.chart c p) ∧
      (∀ (c : Bool) (p : Pt2),
        unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
          unitKerrHorInv33 b p * H33 c p = 0) ∧
      (∀ (c : Bool) (i : Fin 3), ∀ p ∈ stereoDisk2 4,
        kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) i p +
          kerrF2OmegaPointwise b hb c (ω_in.chart c) i p = 0) ∧
      ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0 ∧ ω_in.chart c p = 0) → x = 0) := by
  obtain ⟨f₁, f₂, g₀, x₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2,
    hx1, hx2, hxG, hx0_1, hx0_2, hx0_G, hx0⟩ :=
    exists_smooth_of_ker_subextremalQShearCLM b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  let H₁ := unifPullSym2Smooth b W₀
  let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
  let H22 := fun c => planar22OfKilling c (fun a d => (H₁ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₁ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₁ a d).chart c)
  obtain ⟨hH_ht, hH_tr, hH_inj⟩ :=
    planar_unifPullSym2Smooth_tracefree_and_inj b hb f₁ f₂ hf₁ hf₂
  have hω_ev : SmoothSphereFn.halfTurnLinear ω_in = ω_in := by
    dsimp [ω_in]; rw [map_smul, halfTurnLinear_unifPullScalarSmooth b g₀ hg₀]
  have hω_ht : ∀ (c : Bool) (p : Pt2), ω_in.chart c (halfTurn2 p) = ω_in.chart c p := fun c p =>
    congrFun (congrArg (fun g => g.chart c) hω_ev) p
  obtain ⟨F2s, hF2s_eq, hF2s_ch⟩ := ((kerrLiftedCLMs_smooth_eval b hb).1 (0 + 2) H₁).1
  obtain ⟨F2o, hF2o_eq, hF2o_ch⟩ := ((kerrLiftedCLMs_smooth_eval b hb).2.1 (0 + 2) ω_in).1
  let F2 : Sym2KillingL := fun a d => F2s a d + F2o a d
  let F2_fn : Fin 3 → Bool → Pt2 → ℝ := fun i c p =>
    kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) i p +
      kerrF2OmegaPointwise b hb c (ω_in.chart c) i p
  have hF2_ch : ∀ (c : Bool) (a d : Fin 3), ∀ p ∈ stereoDisk2 4,
      (F2 a d).chart c p =
        killingChartOfPlanar c (F2_fn 0 c) (F2_fn 1 c) (F2_fn 2 c) a d p := by
    intro c a d p hp
    change (F2s a d).chart c p + (F2o a d).chart c p = _
    rw [hF2s_ch c a d p hp, hF2o_ch c a d p hp]
    dsimp [F2_fn]
    unfold killingChartOfPlanar; ring
  have hH_cd : ∀ c : Bool,
      ContDiff ℝ smoothOrder (H22 c) ∧
      ContDiff ℝ smoothOrder (H23 c) ∧
      ContDiff ℝ smoothOrder (H33 c) := fun c => by
    have hcd := fun a d => (H₁ a d).smooth c
    have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    refine ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
  have hF2_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      F2_fn 0 c (halfTurn2 p) = F2_fn 0 c p ∧
      F2_fn 1 c (halfTurn2 p) = F2_fn 1 c p ∧
      F2_fn 2 c (halfTurn2 p) = F2_fn 2 c p := by
    intro c p hp
    have ht_i := fun i : Fin 3 =>
      kerrF2_and_kerrF5_halfTurn2_on b hb c (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        (ω_in.smooth c) (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (hω_ht c) hp i
    exact ⟨by dsimp [F2_fn]; rw [(ht_i 0).1, (ht_i 0).2.1],
           by dsimp [F2_fn]; rw [(ht_i 1).1, (ht_i 1).2.1],
           by dsimp [F2_fn]; rw [(ht_i 2).1, (ht_i 2).2.1]⟩
  have hF2_V :
      kerrF2Sym2CLM b hb (0 + 2)
        (unifPullSym2CLM b hb (0 + 4) (roundSpin2SynthH (0 + 4) (x₀.1.1.1.1, x₀.1.2.1.1))) +
      kerrF2OmegaCLM b hb (0 + 2) ((2 : ℝ) • unifPullScalarCLM b hb (0 + 4) x₀.2.1) =
      smoothToSym2KillingH (0 + 2) F2 := by
    have e1 : x₀.1.1.1.1 = smoothToSphereH ((0 + 4) + 2) f₁ := hx0_1
    have e2 : x₀.1.2.1.1 = smoothToSphereH ((0 + 4) + 2) f₂ := hx0_2
    have eG : x₀.2.1 = smoothToSphereH (0 + 4) g₀ := hx0_G
    have e3 : smoothToSym2KillingH (0 + 4) H₁ = smoothToSym2KillingH ((0 + 2) + 2) H₁ := rfl
    have e4 : smoothToSphereH (0 + 4) ω_in = smoothToSphereH ((0 + 2) + 2) ω_in := rfl
    rw [e1, e2, eG, roundSpin2SynthH_smooth (0 + 4) f₁ f₂,
        unifPullSym2CLM_smooth b hb (0 + 4) W₀, e3, hF2s_eq,
        unifPullScalarCLM_smooth b hb (0 + 4) g₀, ← smoothToSphereH_smul, e4, hF2o_eq]
    ext a d; simp [F2, smoothToSym2KillingH, smoothToSphereH_add]
  obtain ⟨hdiv0, hcurl0, htr0⟩ :=
    subextremalQShearCLM_apply_eq_zero b hb 0 x₀ (smoothToSym2KillingH (0 + 2) F2) hF2_V hx0
  have hpt := (unifPush_vanishing_of_disk4_planar 2 b hb F2
    (F2_fn 0) (F2_fn 1) (F2_fn 2) hF2_ch hF2_ht hdiv0 hcurl0).2 htr0
  refine ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2, hx1, hx2, hxG,
    fun c p => ⟨(hH_ht c p).1, (hH_ht c p).2.1, (hH_ht c p).2.2, hω_ht c p⟩,
    hH_tr, fun c i p hp => by
      fin_cases i
      · exact (hpt c p hp).1
      · exact (hpt c p hp).2.1
      · exact (hpt c p hp).2.2,
    fun hzero => ?_⟩
  obtain ⟨hu1, hu2⟩ := eq_zero_of_roundSpin2SynthSmooth_eq_zero (r := s + 2)
    x.1.1 x.1.2 f₁ f₂ hx1 hx2
    (hH_inj fun c p hp => ⟨(hzero c p hp).1, (hzero c p hp).2.1, (hzero c p hp).2.2.1⟩)
  have hg0_zero : g₀ = 0 :=
    eq_zero_of_unifPullScalarSmooth_disk4_eq_zero b hb g₀ fun c p hp => (hzero c p hp).2.2.2
  have hG_zero : x.2 = 0 := by
    apply Subtype.ext
    rw [hxG, hg0_zero, smoothToSphereH_zero, Submodule.coe_zero]
  exact Prod.ext (Prod.ext hu1 hu2) hG_zero

end TruthMines.SubextremalKerrHorizonGluing
