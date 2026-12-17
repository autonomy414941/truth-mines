import TruthMines.UnconditionalPrimeGaps.Witness49NumBg45
import TruthMines.UnconditionalPrimeGaps.Witness49NumTubes
import TruthMines.UnconditionalPrimeGaps.KroneckerPolyMul

/-!
# Certified `K = 49` Two-Array Marginal Sieve Numerator Lower Bound

Combines the certified `[0, β49]` background `m = 45` simplex tubes (`Witness49NumBg45`),
the 10 erased-tag coordinate profile tubes (`Witness49NumTubes`), and the balanced-tree
Kronecker `S = 88` tube product (`KroneckerPolyMul`) to machine-check the unconditional
lower bound
`(3957655 : ℝ) / 1000000 ≤ (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

def sFastTubeScaleZ (k : SInt) (t : List ℤ × ℕ) : List ℤ × ℕ :=
  optBind (forceSList (t.1.map ofIntS)) ([], 0) fun s =>
  optBind (forceSList (sVecScale k s)) ([], 0) fun cs =>
  optBind (forceIntBList (cs.map toIntS)) ([], 0) fun cz =>
  optBind (forceNatB (sMag k * t.2)) ([], 0) fun e =>
  (cz, e)

lemma inChebTube_sFastTubeScaleZ {S : ℕ} {γ : ℝ} (k : SInt) {t : List ℤ × ℕ} {f : ℝ → ℝ}
    (h : InChebTube S γ t.1 t.2 f) :
    InChebTube S γ (sFastTubeScaleZ k t).1 (sFastTubeScaleZ k t).2
      (fun x => ((toIntS k : ℤ) : ℝ) * f x) := by
  dsimp only [sFastTubeScaleZ]
  rw [forceSList_eq, optBind_some, forceSList_eq, optBind_some, forceIntBList_eq, optBind_some,
    forceNatB_eq, optBind_some]
  have hcs : (((sVecScale k ((t.1.map ofIntS).map normS)).map normS).map toIntS) =
      chebScaleZ (toIntS k) t.1 := by
    rw [map_toIntS_normS, map_toIntS_sVecScale, map_toIntS_normS]
    simp [List.map_map, Function.comp_def]
  have he : sMag k * t.2 = (toIntS k).natAbs * t.2 := by rw [sMag_eq_natAbs]
  dsimp only
  rw [hcs, he]
  exact h.scale_int (toIntS k)

def sFastTubeAddZ (t1 t2 : List ℤ × ℕ) : List ℤ × ℕ :=
  optBind (forceSList (t1.1.map ofIntS)) ([], 0) fun s1 =>
  optBind (forceSList (t2.1.map ofIntS)) ([], 0) fun s2 =>
  optBind (forceSList (sVecAdd s1 s2)) ([], 0) fun cs =>
  optBind (forceIntBList (cs.map toIntS)) ([], 0) fun cz =>
  optBind (forceNatB (t1.2 + t2.2)) ([], 0) fun e =>
  (cz, e)

lemma inChebTube_sFastTubeAddZ {S : ℕ} {γ : ℝ} {t1 t2 : List ℤ × ℕ} {f1 f2 : ℝ → ℝ}
    (h1 : InChebTube S γ t1.1 t1.2 f1) (h2 : InChebTube S γ t2.1 t2.2 f2) :
    InChebTube S γ (sFastTubeAddZ t1 t2).1 (sFastTubeAddZ t1 t2).2
      (fun x => f1 x + f2 x) := by
  dsimp only [sFastTubeAddZ]
  rw [forceSList_eq, optBind_some, forceSList_eq, optBind_some, forceSList_eq, optBind_some,
    forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
  have hcs : (((sVecAdd ((t1.1.map ofIntS).map normS) ((t2.1.map ofIntS).map normS)).map normS).map toIntS) =
      chebAddZ t1.1 t2.1 := by
    rw [map_toIntS_normS, map_toIntS_sVecAdd, map_toIntS_normS, map_toIntS_normS]
    simp [List.map_map, Function.comp_def]
  dsimp only
  rw [hcs]
  exact h1.add h2

def sFastSumFin5 (ts : Fin 5 → List ℤ × ℕ) : List ℤ × ℕ :=
  sFastTubeAddZ (ts 0) (sFastTubeAddZ (ts 1) (sFastTubeAddZ (ts 2) (sFastTubeAddZ (ts 3) (ts 4))))

lemma inChebTube_sFastSumFin5 {S : ℕ} {γ : ℝ}
    (ts : Fin 5 → List ℤ × ℕ) (fs : Fin 5 → ℝ → ℝ)
    (h : ∀ p : Fin 5, InChebTube S γ (ts p).1 (ts p).2 (fs p)) :
    InChebTube S γ (sFastSumFin5 ts).1 (sFastSumFin5 ts).2 (fun x => ∑ p : Fin 5, fs p x) := by
  have hsum := inChebTube_sFastTubeAddZ (h 0)
    (inChebTube_sFastTubeAddZ (h 1)
      (inChebTube_sFastTubeAddZ (h 2)
        (inChebTube_sFastTubeAddZ (h 3) (h 4))))
  refine inChebTube_congr_fn hsum ?_
  ext x
  rw [Fin.sum_univ_five]
  ring

def mkVec5 {α : Type} (a0 a1 a2 a3 a4 : α) : Fin 5 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | _ => a4

lemma mkVec5_apply {α : Type} (f : Fin 5 → α) (p : Fin 5) :
    mkVec5 (f 0) (f 1) (f 2) (f 3) (f 4) p = f p := by
  fin_cases p <;> rfl

def intNonnegB : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

lemma le_of_intNonnegB_sub {a b : ℤ} (h : intNonnegB (a - b) = true) : b ≤ a := by
  cases hd : a - b with
  | ofNat n =>
      have hnn : (0 : ℤ) ≤ Int.ofNat n := Int.ofNat_zero_le n
      omega
  | negSucc n => rw [hd] at h; cases h

def numerator49_check_gen (bgB : Fin 5 → Fin 5 → List ℤ × ℕ)
    (tF tU : Fin 5 → List ℤ × ℕ) : Bool :=
  let B := fastPow2 200
  optBind (forceNatB (fastPow2 8)) false fun cap =>
  optBind (forceNatBList (mkTreePows 8 B).2) false fun pows =>
  optBind (forceNatB (fastPow2 89)) false fun sh89 =>
  let mkD := fun p =>
    sFastTubeAddZ (sFastTubeScaleZ (.pos 2) (tF p)) (sFastTubeScaleZ (.neg 1) (tU p))
  optBind (forceTubeB (mkD 0)) false fun d0 =>
  optBind (forceTubeB (mkD 1)) false fun d1 =>
  optBind (forceTubeB (mkD 2)) false fun d2 =>
  optBind (forceTubeB (mkD 3)) false fun d3 =>
  optBind (forceTubeB (mkD 4)) false fun d4 =>
  let dVec := mkVec5 d0 d1 d2 d3 d4
  let tot := sFastSumFin5 fun p =>
    sFastSumFin5 fun q =>
      sTubeMul88K cap B pows sh89 152 (bgB p q)
        (sTubeMul88K cap B pows sh89 104 (dVec p) (tU q))
  let pint := (sPolyInt (.pos 59) 125 (tot.1.map ofIntS)).map toIntS
  let perr : ℕ := ceilDivNat (118 * tot.2) 125 + 3 * tot.1.length
  let L := pint.sum - (perr : ℤ)
  intNonnegB ((49 * 1000000 * L) - ((3957655 : ℤ) * twoPowZ 88))

theorem numerator49_ge_of_check
    {bgB : Fin 5 → Fin 5 → List ℤ × ℕ} {tF tU : Fin 5 → List ℤ × ℕ}
    {bgFn : Fin 5 → Fin 5 → ℝ → ℝ} {fFn uFn : Fin 5 → ℝ → ℝ}
    (hbg : ∀ p q, InChebTube 88 β49 (bgB p q).1 (bgB p q).2 (bgFn p q))
    (hF : ∀ p, InChebTube 88 β49 (tF p).1 (tF p).2 (fFn p))
    (hU : ∀ q, InChebTube 88 β49 (tU q).1 (tU q).2 (uFn q))
    (hok : numerator49_check_gen bgB tF tU = true) :
    (3957655 : ℝ) / 1000000 ≤
      (49 : ℝ) * ∫ τ in (0 : ℝ)..β49,
        ∑ p : Fin 5, ∑ q : Fin 5,
          bgFn p q τ * (2 * fFn p τ * uFn q τ - uFn p τ * uFn q τ) := by
  dsimp only [numerator49_check_gen] at hok
  rw [forceNatB_eq, optBind_some, forceNatBList_eq, optBind_some, forceNatB_eq, optBind_some,
    forceTubeB_eq, optBind_some, forceTubeB_eq, optBind_some, forceTubeB_eq, optBind_some,
    forceTubeB_eq, optBind_some, forceTubeB_eq, optBind_some] at hok
  set B := fastPow2 200
  set mkD := fun p : Fin 5 =>
    sFastTubeAddZ (sFastTubeScaleZ (.pos 2) (tF p)) (sFastTubeScaleZ (.neg 1) (tU p))
  set dVec := mkVec5 (mkD 0) (mkD 1) (mkD 2) (mkD 3) (mkD 4)
  set tot := sFastSumFin5 fun p =>
    sFastSumFin5 fun q =>
      sTubeMul88K (fastPow2 8) B (mkTreePows 8 B).2 (fastPow2 89) 152 (bgB p q)
        (sTubeMul88K (fastPow2 8) B (mkTreePows 8 B).2 (fastPow2 89) 104 (dVec p) (tU q))
  have hd : ∀ p : Fin 5,
      InChebTube 88 β49 (dVec p).1 (dVec p).2 (fun τ => 2 * fFn p τ - uFn p τ) := by
    intro p
    have hp_eq : dVec p = mkD p := mkVec5_apply mkD p
    rw [hp_eq]
    have hraw := inChebTube_sFastTubeAddZ
      (inChebTube_sFastTubeScaleZ (.pos 2) (hF p))
      (inChebTube_sFastTubeScaleZ (.neg 1) (hU p))
    refine inChebTube_congr_fn hraw ?_
    ext τ
    dsimp [toIntS]
    ring
  have hpair : ∀ p q : Fin 5,
      let prod := sTubeMul88K (fastPow2 8) B (mkTreePows 8 B).2 (fastPow2 89) 152 (bgB p q)
        (sTubeMul88K (fastPow2 8) B (mkTreePows 8 B).2 (fastPow2 89) 104 (dVec p) (tU q))
      InChebTube 88 β49 prod.1 prod.2
        (fun τ => bgFn p q τ * (2 * fFn p τ * uFn q τ - uFn p τ * uFn q τ)) := by
    intro p q
    have hdu := inChebTube_sTubeMul88K β49_pos 8 B 104 (hd p) (hU q)
    have h3 := inChebTube_sTubeMul88K β49_pos 8 B 152 (hbg p q) hdu
    refine inChebTube_congr_fn h3 ?_
    ext τ; ring
  have htot : InChebTube 88 β49 tot.1 tot.2
      (fun τ => ∑ p : Fin 5, ∑ q : Fin 5,
        bgFn p q τ * (2 * fFn p τ * uFn q τ - uFn p τ * uFn q τ)) :=
    inChebTube_sFastSumFin5 _ _ fun p =>
      inChebTube_sFastSumFin5 _ _ fun q => hpair p q
  have hint := inChebTube_polyIntZ β49_pos htot 59 (by norm_num : 0 < 125)
  have hpt := hint.2 β49 ⟨β49_pos.le, le_rfl⟩
  have hscale1 : (((59 : ℤ) : ℝ) / ((125 : ℕ) : ℝ)) * (2 / β49) = 1 := by
    unfold β49; norm_num
  have hat1 : evalChebScaled 88 β49 (polyIntZ 59 125 tot.1) β49 =
      (((polyIntZ 59 125 tot.1).sum : ℤ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    unfold evalChebScaled
    rw [div_self β49_pos.ne', show (2 : ℝ) * 1 - 1 = 1 by norm_num, evalChebZ_at_one, mul_comm]
  have hpint_eq : (sPolyInt (.pos 59) 125 (tot.1.map ofIntS)).map toIntS =
      polyIntZ 59 125 tot.1 := by
    rw [map_toIntS_sPolyInt _ (by norm_num : 0 < 125)]
    have hmap : (tot.1.map ofIntS).map toIntS = tot.1 := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]; rfl
  have herr_eq : ceilDivNat (2 * (59 : ℤ).natAbs * tot.2) 125 + 3 * tot.1.length =
      ceilDivNat (118 * tot.2) 125 + 3 * tot.1.length := by rfl
  dsimp only at hpt
  rw [hscale1, one_mul, hat1, herr_eq, ← hpint_eq] at hpt
  set pint := (sPolyInt (.pos 59) 125 (tot.1.map ofIntS)).map toIntS
  set perr : ℕ := ceilDivNat (118 * tot.2) 125 + 3 * tot.1.length
  set L : ℤ := pint.sum - (perr : ℤ)
  set I : ℝ := ∫ τ in (0 : ℝ)..β49,
    ∑ p : Fin 5, ∑ q : Fin 5, bgFn p q τ * (2 * fFn p τ * uFn q τ - uFn p τ * uFn q τ)
  have hI_ge : (L : ℝ) * ((2 : ℝ)⁻¹ ^ 88) ≤ I := by
    have hneg : (pint.sum : ℝ) * ((2 : ℝ)⁻¹ ^ 88) - I ≤ (perr : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
      have := neg_abs_le (I - (pint.sum : ℝ) * ((2 : ℝ)⁻¹ ^ 88))
      linarith [hpt]
    have hL_cast : (L : ℝ) = (pint.sum : ℝ) - (perr : ℝ) := by dsimp [L]; push_cast; rfl
    rw [hL_cast, sub_mul]
    linarith
  have hZ : (3957655 : ℤ) * twoPowZ 88 ≤ 49 * 1000000 * L := le_of_intNonnegB_sub hok
  have hR : (3957655 : ℝ) * ((2 : ℝ) ^ 88) ≤ 49 * 1000000 * (L : ℝ) := by
    rw [twoPowZ_eq 88] at hZ
    have hcast : (((3957655 : ℤ) * ((2 : ℤ) ^ 88) : ℤ) : ℝ) ≤ ((49 * 1000000 * L : ℤ) : ℝ) :=
      Int.cast_le.mpr hZ
    push_cast at hcast
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 88 := by positivity
  have hcancel : ((2 : ℝ) ^ 88) * ((2 : ℝ)⁻¹ ^ 88) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
  have hmulR : (3957655 : ℝ) ≤ 49 * 1000000 * ((L : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by
    have h := mul_le_mul_of_nonneg_right hR hpow_pos.le
    calc (3957655 : ℝ) = (3957655 : ℝ) * (((2 : ℝ) ^ 88) * ((2 : ℝ)⁻¹ ^ 88)) := by
            rw [hcancel, mul_one]
      _ = ((3957655 : ℝ) * ((2 : ℝ) ^ 88)) * ((2 : ℝ)⁻¹ ^ 88) := by ring
      _ ≤ (49 * 1000000 * (L : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) := h
      _ = 49 * 1000000 * ((L : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) := by ring
  linarith

theorem numerator49_cert_ok :
    numerator49_check_gen bg45Beta49_data tildeF49_data tildeU49_data = true := by
  decide +kernel

/-- **Certified `K = 49` Two-Array Marginal Sieve Numerator Lower Bound**:
`49 * twoArrayMarginalEnergy α49 β49 0 F49 U49 ≥ 3.957655`. -/
theorem twoArrayMarginalEnergy_49_ge :
    (3957655 : ℝ) / 1000000 ≤ (49 : ℝ) * twoArrayMarginalEnergy α49 β49 0 F49 U49 := by
  have hcollapse :=
    twoArrayMarginalEnergy_symChebProfile_eq (m_sub3 := 45) (T_extra := 4) (α := α49)
      54 β49_pos.le cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49
  change (3957655 : ℝ) / 1000000 ≤
    (49 : ℝ) * twoArrayMarginalEnergy α49 β49 (0 : Fin 49)
      (symChebProfile 49 4 54 α49 α49 cg49 cphis49 cHF0_49 cHF_49)
      (symChebProfile 49 4 54 α49 β49 cg49 cphis49 cHU0_49 cHU_49)
  rw [hcollapse]
  exact numerator49_ge_of_check
    inChebTube_bg45Beta49 inChebTube_tildeF49_data inChebTube_tildeU49_data numerator49_cert_ok

end TruthMines.UnconditionalPrimeGaps
