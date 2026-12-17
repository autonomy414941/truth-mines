import TruthMines.UnconditionalPrimeGaps.Witness49BgPowers

/-!
# Certified `K = 49` Tagged Background Simplex Densities and Two-Array Marginal Numerator

Certifies `48`-mode `S_R = 88` Chebyshev polynomial tubes on `[0, α49]` for all `5 × 5 × 5`
background simplex convolution densities `bgDensity g49 φ49 (42 + idx) p q` (`m = 45..49`)
and proves the machine-checked numerator lower bound
`3957655 / 1000000 ≤ 49 * twoArrayMarginalEnergy α49 β49 0 F49 U49`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: `SInt` Chebyshev Multiplication, Exact Rational Affine Composition & `S = 88` Tube Products -/

def forceTubeB (t : List ℤ × ℕ) : Option (List ℤ × ℕ) :=
  optBind (forceIntBList t.1) none fun c =>
  optBind (forceNatB t.2) none fun e =>
  some (c, e)

@[simp] lemma forceTubeB_eq (t : List ℤ × ℕ) : forceTubeB t = some t := by
  rcases t with ⟨c, e⟩
  simp [forceTubeB]

def sChebAddAt : ℕ → SInt → List SInt → List SInt
  | 0, v, [] => [v]
  | 0, v, a :: as => sAdd a v :: as
  | n + 1, v, [] => .pos 0 :: sChebAddAt n v []
  | n + 1, v, a :: as => a :: sChebAddAt n v as

lemma map_toIntS_sChebAddAt :
    ∀ (idx : ℕ) (v : SInt) (cs : List SInt),
      (sChebAddAt idx v cs).map toIntS = chebAddAtZ idx (toIntS v) (cs.map toIntS)
  | 0, _, [] => rfl
  | 0, v, a :: as => by simp [sChebAddAt, chebAddAtZ]
  | n + 1, v, [] => by simp [sChebAddAt, chebAddAtZ, toIntS, map_toIntS_sChebAddAt n v []]
  | n + 1, v, a :: as => by simp [sChebAddAt, chebAddAtZ, map_toIntS_sChebAddAt n v as]

def sChebMulRow (m : ℕ) (a : SInt) : ℕ → List SInt → List SInt → List SInt
  | _, [], acc => acc
  | n, b :: bs, acc =>
      let p := sMul a b
      let acc1 := sChebAddAt (m + n) p (sChebAddAt (natDist m n) p acc)
      sChebMulRow m a (n + 1) bs acc1

lemma map_toIntS_sChebMulRow (m : ℕ) (a : SInt) :
    ∀ (bs : List SInt) (n : ℕ) (acc : List SInt),
      (sChebMulRow m a n bs acc).map toIntS =
        chebMulRowZ m (toIntS a) n (bs.map toIntS) (acc.map toIntS)
  | [], _, _ => rfl
  | b :: bs, n, acc => by
      simp only [sChebMulRow, chebMulRowZ, List.map_cons,
        map_toIntS_sChebMulRow m a bs (n + 1), map_toIntS_sChebAddAt, toIntS_sMul]

def sChebMulAux (bs : List SInt) : ℕ → List SInt → List SInt → List SInt
  | _, [], acc => acc
  | m, a :: as, acc =>
      optBind (forceSList (sChebMulRow m a 0 bs acc)) [] fun acc' =>
      sChebMulAux bs (m + 1) as acc'

lemma map_toIntS_sChebMulAux (bs : List SInt) :
    ∀ (as : List SInt) (m : ℕ) (acc : List SInt),
      (sChebMulAux bs m as acc).map toIntS =
        chebMulAuxZ (bs.map toIntS) m (as.map toIntS) (acc.map toIntS)
  | [], _, _ => rfl
  | a :: as, m, acc => by
      simp only [sChebMulAux, chebMulAuxZ, List.map_cons, forceSList_eq, optBind_some,
        map_toIntS_sChebMulAux bs as (m + 1), map_toIntS_normS, map_toIntS_sChebMulRow]

def sChebMul (as bs : List SInt) : List SInt :=
  sChebMulAux bs 0 as []

lemma map_toIntS_sChebMul (as bs : List SInt) :
    (sChebMul as bs).map toIntS = chebMulZ (as.map toIntS) (bs.map toIntS) :=
  map_toIntS_sChebMulAux bs as 0 []

lemma ceilDivNat_mul_left {d e : ℕ} (hd : 0 < d) : ceilDivNat (d * e) d = e := by
  unfold ceilDivNat
  have hrew : d * e + d - 1 = (d - 1) + d * e := by omega
  rw [hrew, Nat.add_mul_div_left (d - 1) e hd, Nat.div_eq_of_lt (by omega : d - 1 < d), Nat.zero_add]

def sAffineTail (u : List SInt) (q : ℕ) :
    List SInt → List SInt → List SInt → List SInt → List SInt
  | [], _, _, acc => acc
  | c :: cs, qk, qkp1, acc =>
      let term := sVecScale (sMul c (.pos (q ^ cs.length))) qk
      optBind (forceSList (sVecAdd acc term)) [] fun acc' =>
      optBind (forceSList (sVecSub (sChebMul u qkp1) (sVecScale (.pos (q * q)) qk))) [] fun qkp2 =>
      sAffineTail u q cs qkp1 qkp2 acc'

private lemma evalChebZ_sAffineTail (pB pA : ℤ) {q : ℕ} (hq : 0 < q) (z : ℝ) :
    let u : List SInt := [ofIntS pB, ofIntS pA]
    let uZ : ℝ := ((pB : ℝ) + (pA : ℝ) * z) / (q : ℝ)
    ∀ (cs : List SInt) (k : ℕ) (qk qkp1 acc : List SInt),
      evalChebZ (qk.map toIntS) z = ((q : ℝ) ^ k) * chebT k uZ →
      evalChebZ (qkp1.map toIntS) z = ((q : ℝ) ^ (k + 1)) * chebT (k + 1) uZ →
      (q : ℝ) * evalChebZ ((sAffineTail u q cs qk qkp1 acc).map toIntS) z =
        (q : ℝ) * evalChebZ (acc.map toIntS) z +
          ((q : ℝ) ^ (k + cs.length)) * evalChebAux k (cs.map toIntS) uZ := by
  intro u uZ cs
  induction cs with
  | nil =>
      intro k qk qkp1 acc _ _
      simp [sAffineTail]
  | cons c cs ih =>
      intro k qk qkp1 acc hqk hqkp1
      have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
      simp only [sAffineTail, forceSList_eq, optBind_some, List.map_cons, List.length_cons]
      have hu_val : evalChebZ (u.map toIntS) z = (q : ℝ) * uZ := by
        dsimp [u, uZ]
        simp only [List.map_cons, List.map_nil, toIntS_ofIntS, evalChebZ, evalChebAux, chebT]
        field_simp [hqR]; ring
      set acc' := (sVecAdd acc (sVecScale (sMul c (.pos (q ^ cs.length))) qk)).map normS
      set qkp2 := (sVecSub (sChebMul u qkp1) (sVecScale (.pos (q * q)) qk)).map normS
      have hacc' : evalChebZ (acc'.map toIntS) z =
          evalChebZ (acc.map toIntS) z +
            (toIntS c : ℝ) * ((q : ℝ) ^ (k + cs.length)) * chebT k uZ := by
        dsimp [acc']
        rw [map_toIntS_normS, map_toIntS_sVecAdd, map_toIntS_sVecScale,
          evalChebZ_chebAddZ, evalChebZ_chebScaleZ, toIntS_sMul, hqk]
        have htp1 : toIntS (SInt.pos (q ^ cs.length)) = ((q ^ cs.length : ℕ) : ℤ) := rfl
        rw [htp1]; push_cast; rw [pow_add]; ring
      have hqkp2 : evalChebZ (qkp2.map toIntS) z =
          ((q : ℝ) ^ (k + 1 + 1)) * chebT (k + 1 + 1) uZ := by
        dsimp [qkp2, sVecSub]
        rw [map_toIntS_normS, map_toIntS_sVecAdd, map_toIntS_sNeg, map_toIntS_sChebMul,
          map_toIntS_sVecScale, evalChebZ_chebAddZ, evalChebZ_chebScaleZ, evalChebZ_chebMulZ,
          evalChebZ_chebScaleZ, hu_val, hqkp1, hqk]
        have htp2 : toIntS (SInt.pos (q * q)) = ((q * q : ℕ) : ℤ) := rfl
        have hk2 : k + 1 + 1 = k + 2 := rfl
        rw [htp2, hk2, chebT_add_two k uZ]; push_cast; ring
      rw [ih (k + 1) qkp1 qkp2 acc' hqkp1 hqkp2, hacc']
      simp only [evalChebAux]
      have hexp1 : k + 1 + cs.length = k + (cs.length + 1) := by omega
      rw [hexp1, pow_add (q : ℝ) k (cs.length + 1), pow_succ (q : ℝ) cs.length,
        pow_add (q : ℝ) k cs.length]
      ring

def sAffineTube (pB pA : ℤ) (q : ℕ) (cs : List ℤ) (eps : ℕ) : List ℤ × ℕ :=
  match cs with
  | [] => ([], eps)
  | c0 :: rest =>
      let u : List SInt := [ofIntS pB, ofIntS pA]
      let cS : List SInt := (c0 :: rest).map ofIntS
      let accS := sAffineTail u q cS [.pos 1] u []
      let qPow := q ^ rest.length
      optBind (forceSList (accS.map (fun x => sEdivNat x qPow))) ([], 0) fun outS =>
      optBind (forceIntBList (outS.map toIntS)) ([], 0) fun outZ =>
      optBind (forceNatB (eps + accS.length)) ([], 0) fun eOut =>
      (outZ, eOut)

private lemma evalChebScaled_sAffineTail_cons (S : ℕ) (γ₁ γ₂ : ℝ) (pB pA : ℤ) {q : ℕ} (hq : 0 < q)
    (c0 : ℤ) (rest : List ℤ) {L : ℝ → ℝ}
    (hL_z : ∀ x : ℝ, 2 * (L x / γ₁) - 1 = ((pB : ℝ) + (pA : ℝ) * (2 * (x / γ₂) - 1)) / (q : ℝ))
    (x : ℝ) :
    let u : List SInt := [ofIntS pB, ofIntS pA]
    let accS := sAffineTail u q ((c0 :: rest).map ofIntS) [.pos 1] u []
    evalChebScaled S γ₂ (accS.map toIntS) x =
      (((q ^ rest.length : ℕ) : ℝ)) * evalChebScaled S γ₁ (c0 :: rest) (L x) := by
  intro u accS
  set z₂ := 2 * (x / γ₂) - 1
  set uZ := ((pB : ℝ) + (pA : ℝ) * z₂) / (q : ℝ)
  have hqR : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hq0 : evalChebZ (([SInt.pos 1] : List SInt).map toIntS) z₂ = ((q : ℝ) ^ 0) * chebT 0 uZ := by
    simp [toIntS, evalChebZ, evalChebAux, chebT]
  have hq1 : evalChebZ (u.map toIntS) z₂ = ((q : ℝ) ^ 1) * chebT 1 uZ := by
    dsimp [u, uZ]
    simp only [List.map_cons, List.map_nil, toIntS_ofIntS, evalChebZ, evalChebAux, chebT, pow_one]
    field_simp [hqR]; ring
  have hmain := evalChebZ_sAffineTail pB pA hq z₂ ((c0 :: rest).map ofIntS) 0 [.pos 1] u [] hq0 hq1
  have hcs_map : ((c0 :: rest).map ofIntS).map toIntS = c0 :: rest := by
    simp [List.map_map, Function.comp_def]
  have hnil : evalChebZ (([] : List SInt).map toIntS) z₂ = 0 := rfl
  rw [hcs_map, hnil, mul_zero, zero_add, zero_add] at hmain
  have hlen : ((c0 :: rest).map ofIntS).length = rest.length + 1 := by simp
  rw [hlen, pow_succ (q : ℝ) rest.length] at hmain
  have hcancel : evalChebZ (accS.map toIntS) z₂ =
      ((q : ℝ) ^ rest.length) * evalChebZ (c0 :: rest) uZ := by
    apply mul_left_cancel₀ hqR
    dsimp [accS]
    rw [hmain]
    unfold evalChebZ; ring
  unfold evalChebScaled
  rw [hL_z x, show ((pB : ℝ) + (pA : ℝ) * (2 * (x / γ₂) - 1)) / (q : ℝ) = uZ from rfl,
    show 2 * (x / γ₂) - 1 = z₂ from rfl, hcancel]
  push_cast; ring

theorem inChebTube_sAffineTube_poly (S : ℕ) (γ₁ : ℝ) {γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (pB pA : ℤ) {q : ℕ} (hq : 0 < q) (cs : List ℤ) {L : ℝ → ℝ} (hL_cont : Continuous L)
    (hL_z : ∀ x : ℝ, 2 * (L x / γ₁) - 1 = ((pB : ℝ) + (pA : ℝ) * (2 * (x / γ₂) - 1)) / (q : ℝ)) :
    InChebTube S γ₂ (sAffineTube pB pA q cs 0).1 (sAffineTube pB pA q cs 0).2
      (fun x => evalChebScaled S γ₁ cs (L x)) := by
  cases cs with
  | nil =>
      refine ⟨(continuous_evalChebScaled S γ₁ []).comp hL_cont, fun x _ => ?_⟩
      simp [sAffineTube, evalChebScaled, evalChebZ, evalChebAux]
  | cons c0 rest =>
      dsimp only [sAffineTube]
      rw [forceSList_eq, optBind_some, forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
      set u : List SInt := [ofIntS pB, ofIntS pA]
      set accS := sAffineTail u q ((c0 :: rest).map ofIntS) [.pos 1] u []
      set qPow := q ^ rest.length
      have hqPow : 0 < qPow := pow_pos hq rest.length
      have hexact : InChebTube S γ₂ (accS.map toIntS) 0
          (fun x => ((1 : ℤ) : ℝ) * (((qPow : ℕ) : ℝ) * evalChebScaled S γ₁ (c0 :: rest) (L x))) := by
        have hfun : (fun x => ((1 : ℤ) : ℝ) * (((qPow : ℕ) : ℝ) * evalChebScaled S γ₁ (c0 :: rest) (L x))) =
            evalChebScaled S γ₂ (accS.map toIntS) := by
          ext x
          rw [Int.cast_one, one_mul]
          exact (evalChebScaled_sAffineTail_cons S γ₁ γ₂ pB pA hq c0 rest hL_z x).symm
        rw [hfun]
        exact InChebTube.of_poly S γ₂ (accS.map toIntS)
      have hdiv := hexact.divInt hγ₂ 1 hqPow
      have hmap_eq : ((accS.map (fun x => sEdivNat x qPow)).map normS).map toIntS =
          (accS.map toIntS).map (fun c => (1 * c) / (qPow : ℤ)) := by
        rw [map_toIntS_normS, List.map_map, List.map_map]
        refine List.map_congr_left (fun x _ => ?_)
        simp [toIntS_sEdivNat x hqPow]
      have herr_eq : ceilDivNat ((1 : ℤ).natAbs * 0) qPow + (accS.map toIntS).length =
          0 + accS.length := by
        simp [ceilDivNat, Nat.div_eq_of_lt (by omega : qPow - 1 < qPow)]
      have hfn_eq : (fun x => (((1 : ℤ) : ℝ) / (qPow : ℝ)) *
          (((1 : ℤ) : ℝ) * (((qPow : ℕ) : ℝ) * evalChebScaled S γ₁ (c0 :: rest) (L x)))) =
          (fun x => evalChebScaled S γ₁ (c0 :: rest) (L x)) := by
        ext x
        have hqPowR : (qPow : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqPow).ne'
        push_cast; field_simp [hqPowR]
      rw [← hmap_eq, herr_eq, hfn_eq] at hdiv
      exact hdiv

theorem inChebTube_sAffineTube (S : ℕ) {γ₁ γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (pB pA : ℤ) {q : ℕ} (hq : 0 < q) {cs : List ℤ} {eps : ℕ} {f : ℝ → ℝ}
    (hf : InChebTube S γ₁ cs eps f) {L : ℝ → ℝ} (hL_cont : Continuous L)
    (hL_mem : ∀ x ∈ Icc 0 γ₂, L x ∈ Icc 0 γ₁)
    (hL_z : ∀ x : ℝ, 2 * (L x / γ₁) - 1 = ((pB : ℝ) + (pA : ℝ) * (2 * (x / γ₂) - 1)) / (q : ℝ)) :
    InChebTube S γ₂ (sAffineTube pB pA q cs eps).1 (sAffineTube pB pA q cs eps).2
      (fun x => f (L x)) := by
  cases cs with
  | nil =>
      refine ⟨hf.1.comp hL_cont, fun x hx => ?_⟩
      have hpt := hf.2 (L x) (hL_mem x hx)
      simpa [sAffineTube, evalChebScaled, evalChebZ, evalChebAux] using hpt
  | cons c0 rest =>
      dsimp only [sAffineTube]
      rw [forceSList_eq, optBind_some, forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
      set u : List SInt := [ofIntS pB, ofIntS pA]
      set accS := sAffineTail u q ((c0 :: rest).map ofIntS) [.pos 1] u []
      set qPow := q ^ rest.length
      have hqPow : 0 < qPow := pow_pos hq rest.length
      have hscaled : InChebTube S γ₂ (accS.map toIntS) (qPow * eps)
          (fun x => ((qPow : ℕ) : ℝ) * f (L x)) := by
        refine ⟨continuous_const.mul (hf.1.comp hL_cont), fun x hx => ?_⟩
        rw [evalChebScaled_sAffineTail_cons S γ₁ γ₂ pB pA hq c0 rest hL_z x,
          ← mul_sub, abs_mul, abs_of_pos (Nat.cast_pos.mpr hqPow : (0 : ℝ) < (qPow : ℝ)),
          Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hf.2 (L x) (hL_mem x hx)) (Nat.cast_nonneg _)
      have hdiv := hscaled.divInt hγ₂ 1 hqPow
      have hmap_eq : ((accS.map (fun x => sEdivNat x qPow)).map normS).map toIntS =
          (accS.map toIntS).map (fun c => (1 * c) / (qPow : ℤ)) := by
        rw [map_toIntS_normS, List.map_map, List.map_map]
        refine List.map_congr_left (fun x _ => ?_)
        simp [toIntS_sEdivNat x hqPow]
      have herr_eq : ceilDivNat ((1 : ℤ).natAbs * (qPow * eps)) qPow + (accS.map toIntS).length =
          eps + accS.length := by
        simp [ceilDivNat_mul_left hqPow]
      have hfn_eq : (fun x => (((1 : ℤ) : ℝ) / (qPow : ℝ)) * (((qPow : ℕ) : ℝ) * f (L x))) =
          (fun x => f (L x)) := by
        ext x
        have hqPowR : (qPow : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqPow).ne'
        push_cast; field_simp [hqPowR]
      rw [← hmap_eq, herr_eq, hfn_eq] at hdiv
      exact hdiv

def sTubeMul88 (nKeep : ℕ) (t1 t2 : List ℤ × ℕ) : List ℤ × ℕ :=
  let c12S := sChebMul (t1.1.map ofIntS) (t2.1.map ofIntS)
  let e177 := 2 * (t1.2 * (chebL1Nat t2.1 + t2.2) + chebL1Nat t1.1 * t2.2)
  let sh89 := fastPow2 89
  optBind (forceSList ((c12S.take nKeep).map (fun x => sEdivNat x sh89))) ([], 0) fun cLoS =>
  optBind (forceIntBList (cLoS.map toIntS)) ([], 0) fun cLoZ =>
  optBind (forceNatB (sShiftDownErr e177 89 c12S cLoS)) ([], 0) fun eLo =>
  (cLoZ, eLo)

theorem inChebTube_sTubeMul88 {γ : ℝ} (hγ : 0 < γ) (nKeep : ℕ)
    {t1 t2 : List ℤ × ℕ} {f1 f2 : ℝ → ℝ}
    (h1 : InChebTube 88 γ t1.1 t1.2 f1) (h2 : InChebTube 88 γ t2.1 t2.2 f2) :
    InChebTube 88 γ (sTubeMul88 nKeep t1 t2).1 (sTubeMul88 nKeep t1 t2).2
      (fun x => f1 x * f2 x) := by
  dsimp only [sTubeMul88]
  rw [forceSList_eq, optBind_some, forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
  set c12S := sChebMul (t1.1.map ofIntS) (t2.1.map ofIntS)
  set e177 := 2 * (t1.2 * (chebL1Nat t2.1 + t2.2) + chebL1Nat t1.1 * t2.2)
  set cLoS := ((c12S.take nKeep).map (fun x => sEdivNat x (fastPow2 89))).map normS
  have hc12 : c12S.map toIntS = chebMulZ t1.1 t2.1 := by
    dsimp [c12S]
    rw [map_toIntS_sChebMul]
    simp [List.map_map, Function.comp_def]
  have h177 : InChebTube (88 + 89) γ (c12S.map toIntS) e177 (fun x => f1 x * f2 x) := by
    refine ⟨h1.1.mul h2.1, fun x hx => ?_⟩
    rw [hc12]
    have hmul_eq : evalChebScaled (88 + 89) γ (chebMulZ t1.1 t2.1) x =
        evalChebScaled 88 γ t1.1 x * evalChebScaled 88 γ t2.1 x :=
      evalChebScaled_chebMulZ 88 88 γ t1.1 t2.1 x
    rw [hmul_eq]
    have hsplit : f1 x * f2 x - evalChebScaled 88 γ t1.1 x * evalChebScaled 88 γ t2.1 x =
        (f1 x - evalChebScaled 88 γ t1.1 x) * f2 x +
          evalChebScaled 88 γ t1.1 x * (f2 x - evalChebScaled 88 γ t2.1 x) := by ring
    rw [hsplit]
    have hf2_sup : |f2 x| ≤ ((chebL1Nat t2.1 + t2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
      h2.sup_le hγ hx
    have hP1_sup : |evalChebScaled 88 γ t1.1 x| ≤ (chebL1Nat t1.1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
      simpa using (InChebTube.of_poly 88 γ t1.1).sup_le hγ hx
    have hp1 : |(f1 x - evalChebScaled 88 γ t1.1 x) * f2 x| ≤
        ((t1.2 * (chebL1Nat t2.1 + t2.2) : ℕ) : ℝ) * (((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ 88)) := by
      rw [abs_mul]
      calc |f1 x - evalChebScaled 88 γ t1.1 x| * |f2 x|
          ≤ ((t1.2 : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) *
              (((chebL1Nat t2.1 + t2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
            mul_le_mul (h1.2 x hx) hf2_sup (abs_nonneg _) (by positivity)
        _ = _ := by push_cast; ring
    have hp2 : |evalChebScaled 88 γ t1.1 x * (f2 x - evalChebScaled 88 γ t2.1 x)| ≤
        ((chebL1Nat t1.1 * t2.2 : ℕ) : ℝ) * (((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ 88)) := by
      rw [abs_mul]
      calc |evalChebScaled 88 γ t1.1 x| * |f2 x - evalChebScaled 88 γ t2.1 x|
          ≤ ((chebL1Nat t1.1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) * ((t2.2 : ℝ) * ((2 : ℝ)⁻¹ ^ 88)) :=
            mul_le_mul hP1_sup (h2.2 x hx) (abs_nonneg _) (by positivity)
        _ = _ := by push_cast; ring
    have hpow : ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ 88) = 2 * ((2 : ℝ)⁻¹ ^ (88 + 89)) := by
      have h177_eq : (88 + 89 : ℕ) = 88 + 88 + 1 := rfl
      rw [h177_eq, pow_add, pow_add, pow_one]; ring
    refine (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans ?_)
    dsimp [e177]
    rw [hpow]; push_cast; linarith
  have hsh := h177.shiftDown hγ 88 89 (cLoS.map toIntS)
  rwa [← sShiftDownErr_eq] at hsh

def fastTubeScaleZ (k : ℤ) (t : List ℤ × ℕ) : List ℤ × ℕ :=
  optBind (forceIntBList (chebScaleZ k t.1)) ([], 0) fun c =>
  optBind (forceNatB (k.natAbs * t.2)) ([], 0) fun e =>
  (c, e)

lemma inChebTube_fastTubeScaleZ {S : ℕ} {γ : ℝ} (k : ℤ) {t : List ℤ × ℕ} {f : ℝ → ℝ}
    (h : InChebTube S γ t.1 t.2 f) :
    InChebTube S γ (fastTubeScaleZ k t).1 (fastTubeScaleZ k t).2 (fun x => (k : ℝ) * f x) := by
  dsimp [fastTubeScaleZ]
  rw [forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
  exact h.scale_int k

def fastTubeAddZ (t1 t2 : List ℤ × ℕ) : List ℤ × ℕ :=
  optBind (forceIntBList (chebAddZ t1.1 t2.1)) ([], 0) fun c =>
  optBind (forceNatB (t1.2 + t2.2)) ([], 0) fun e =>
  (c, e)

lemma inChebTube_fastTubeAddZ {S : ℕ} {γ : ℝ} {t1 t2 : List ℤ × ℕ} {f1 f2 : ℝ → ℝ}
    (h1 : InChebTube S γ t1.1 t1.2 f1) (h2 : InChebTube S γ t2.1 t2.2 f2) :
    InChebTube S γ (fastTubeAddZ t1 t2).1 (fastTubeAddZ t1 t2).2 (fun x => f1 x + f2 x) := by
  dsimp [fastTubeAddZ]
  rw [forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
  exact h1.add h2

def fastTubeDivNat (den : ℕ) (t : List ℤ × ℕ) : List ℤ × ℕ :=
  optBind (forceIntBList (t.1.map (fun c => (1 * c) / (den : ℤ)))) ([], 0) fun c =>
  optBind (forceNatB (ceilDivNat t.2 den + t.1.length)) ([], 0) fun e =>
  (c, e)

lemma inChebTube_fastTubeDivNat {S : ℕ} {γ : ℝ} (hγ : 0 < γ) {den : ℕ} (hden : 0 < den)
    {t : List ℤ × ℕ} {f : ℝ → ℝ} (h : InChebTube S γ t.1 t.2 f) :
    InChebTube S γ (fastTubeDivNat den t).1 (fastTubeDivNat den t).2
      (fun x => ((den : ℝ)⁻¹) * f x) := by
  dsimp [fastTubeDivNat]
  rw [forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
  have hd := h.divInt hγ 1 hden
  have h1 : (1 : ℤ).natAbs * t.2 = t.2 := Nat.one_mul t.2
  have hf_eq : (fun x => (((1 : ℤ) : ℝ) / (den : ℝ)) * f x) = (fun x => ((den : ℝ)⁻¹) * f x) := by
    ext x; simp [one_div]
  rwa [h1, hf_eq] at hd

def fastTubeTrunc48 (t : List ℤ × ℕ) : List ℤ × ℕ :=
  optBind (forceIntBList (t.1.take 48)) ([], 0) fun c48 =>
  optBind (forceNatB (shiftDownErr t.2 0 t.1 c48)) ([], 0) fun e48 =>
  (c48, e48)

lemma inChebTube_fastTubeTrunc48 {γ : ℝ} (hγ : 0 < γ) {t : List ℤ × ℕ} {f : ℝ → ℝ}
    (h : InChebTube 88 γ t.1 t.2 f) :
    InChebTube 88 γ (fastTubeTrunc48 t).1 (fastTubeTrunc48 t).2 f := by
  dsimp [fastTubeTrunc48]
  rw [forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some]
  exact h.shiftDown hγ 88 0 (t.1.take 48)

/-! ## Section 2: Certified `bgDensity g49 φ49 (42 + idx)` Tubes (`m = 45..49`) -/

inductive PackedMat : Type
  | mk : (List (List ℤ) × List ℕ) → Option (List ℕ) → ℕ → ℕ → PackedMat

def fastBuildPackedMat (j88In : List ℤ) (eJIn l1In nCols nRows padSh : ℕ) : PackedMat :=
  optBind (forceIntBList j88In) (PackedMat.mk ([], []) none 0 0) fun j88 =>
  optBind (forceNatB eJIn) (PackedMat.mk ([], []) none 0 0) fun eJ =>
  optBind (forceNatB l1In) (PackedMat.mk ([], []) none 0 0) fun l1J =>
  match sBuildRectMatRaw j88 nCols nRows padSh with
  | SMat.mk colsS es =>
      optBind (forceColBListOpt (colsS.map (fun col => col.map toIntS)))
        (PackedMat.mk ([], []) none 0 0) fun colsZ =>
      optBind (forceNatBList es) (PackedMat.mk ([], []) none 0 0) fun esN =>
      optBind (forceOptNatBList (fastPackCols (fastPow2 100) (fastPow2 240) nRows colsZ))
        (PackedMat.mk ([], []) none 0 0) fun pcols =>
      PackedMat.mk (colsZ, esN) pcols eJ l1J
  | SMat.nil => PackedMat.mk ([], []) none 0 0

def fastApplyPM (nRows : ℕ) (pm : PackedMat) (t : List ℤ × ℕ) : List ℤ × ℕ :=
  match pm with
  | PackedMat.mk mat pcols eJ l1J =>
      fastApplyRectConv nRows eJ l1J mat pcols t.1 t.2

lemma inChebTube_fastApplyPM {J P : ℝ → ℝ} {j88 : List ℤ} {eJ l1J : ℕ}
    {t : List ℤ × ℕ} (nCols nRows padSh : ℕ)
    (hJ : InChebTube 88 α49 j88 eJ J)
    (hl1 : (∫ u in (0 : ℝ)..α49, |J u|) ≤ (l1J : ℝ) * ((2 : ℝ)⁻¹ ^ 88))
    (hP : InChebTube 88 α49 t.1 t.2 P) :
    let out := fastApplyPM nRows (fastBuildPackedMat j88 eJ l1J nCols nRows padSh) t
    InChebTube 88 α49 out.1 out.2 (conv0 J P) := by
  dsimp only [fastBuildPackedMat, fastApplyPM]
  rw [forceIntBList_eq, optBind_some, forceNatB_eq, optBind_some, forceNatB_eq, optBind_some]
  obtain ⟨colsS, es, hmk, hmat_eq⟩ := sBuildRectMatRaw_spec j88 nCols nRows padSh
  rw [hmk]
  dsimp only
  rw [forceColBListOpt_eq, optBind_some, forceNatBList_eq, optBind_some, forceOptNatBList_eq, optBind_some]
  rw [fastApplyRectConv_eq]
  have hmat : AllColsValid 88 (evalChebScaled 88 α49 j88) 0
      (colsS.map (fun col => col.map toIntS)) es := by
    have h := inChebTube_buildRectMat j88 nCols nRows padSh
    rw [← hmat_eq] at h
    exact h
  exact inChebTube_applyRectConv hJ hl1 hmat hP

def fastBg0Pair (nRows : ℕ) (pm0b : PackedMat) : List (List ℤ × ℕ) :=
  [0, 1, 2, 3, 4].map fun idx =>
    let m : ℤ := (45 + idx : ℕ)
    let v1 := fastApplyPM nRows pm0b (W43_49_list.getD (idx + 1) ([], 0))
    fastTubeTrunc48 (fastTubeScaleZ m v1)

def fastBg2Pair (nRows : ℕ) (pm0a pm0b pmab : PackedMat) : List (List ℤ × ℕ) :=
  [0, 1, 2, 3, 4].map fun idx =>
    let m : ℕ := 45 + idx
    let m_sub3 : ℕ := 42 + idx
    let v1b := fastApplyPM nRows pm0b (W43_49_list.getD idx ([], 0))
    let v11 := fastApplyPM nRows pm0a v1b
    let v2 := fastApplyPM nRows pmab (W43_49_list.getD (idx + 1) ([], 0))
    let t1 := fastTubeScaleZ (m : ℤ) v2
    let t2 := fastTubeScaleZ ((m * (m_sub3 + 2) : ℕ) : ℤ) v11
    fastTubeTrunc48 (fastTubeAddZ t1 t2)


def fastComputeBgG0Aux (nRows : ℕ) (pm01 pm02 pm03 pm04 : PackedMat) : List (List ℤ × ℕ) :=
  fastBg0Pair nRows pm01 ++ fastBg0Pair nRows pm02 ++
    fastBg0Pair nRows pm03 ++ fastBg0Pair nRows pm04

def fastComputeBgG0 (nCols nRows padSh : ℕ) : List (List ℤ × ℕ) :=
  let mkPM := fun (p q : Fin 5) =>
    fastBuildPackedMat (cJ88_49 p q) (eJ88_49 p q) (l1Site88_49 p q) nCols nRows padSh
  fastComputeBgG0Aux nRows (mkPM 0 1) (mkPM 0 2) (mkPM 0 3) (mkPM 0 4)

def fastComputeBg2SameA (nCols nRows padSh : ℕ) (a b1 b2 : Fin 4) : List (List ℤ × ℕ) :=
  let mkPM := fun (p q : Fin 5) =>
    fastBuildPackedMat (cJ88_49 p q) (eJ88_49 p q) (l1Site88_49 p q) nCols nRows padSh
  let pm0a := mkPM 0 a.succ
  let pm0b1 := mkPM 0 b1.succ
  let pm0b2 := mkPM 0 b2.succ
  let pmab1 := mkPM a.succ b1.succ
  let pmab2 := mkPM a.succ b2.succ
  fastBg2Pair nRows pm0a pm0b1 pmab1 ++ fastBg2Pair nRows pm0a pm0b2 pmab2

def fastComputeBg2SameDiag1 (nCols nRows padSh : ℕ) (a b : Fin 4) : List (List ℤ × ℕ) :=
  let mkPM := fun (p q : Fin 5) =>
    fastBuildPackedMat (cJ88_49 p q) (eJ88_49 p q) (l1Site88_49 p q) nCols nRows padSh
  let pm0a := mkPM 0 a.succ
  let pm0b := mkPM 0 b.succ
  let pmaa := mkPM a.succ a.succ
  let pmab := mkPM a.succ b.succ
  fastBg2Pair nRows pm0a pm0a pmaa ++ fastBg2Pair nRows pm0a pm0b pmab

def fastComputeBg2SameDiag2 (nCols nRows padSh : ℕ) (a b : Fin 4) : List (List ℤ × ℕ) :=
  let mkPM := fun (p q : Fin 5) =>
    fastBuildPackedMat (cJ88_49 p q) (eJ88_49 p q) (l1Site88_49 p q) nCols nRows padSh
  let pm0a := mkPM 0 a.succ
  let pm0b := mkPM 0 b.succ
  let pmab := mkPM a.succ b.succ
  let pmbb := mkPM b.succ b.succ
  fastBg2Pair nRows pm0a pm0b pmab ++ fastBg2Pair nRows pm0b pm0b pmbb

def fastComputeBg2Cross (nCols nRows padSh : ℕ) (a1 b1 a2 : Fin 4) : List (List ℤ × ℕ) :=
  let mkPM := fun (p q : Fin 5) =>
    fastBuildPackedMat (cJ88_49 p q) (eJ88_49 p q) (l1Site88_49 p q) nCols nRows padSh
  let pm0a1 := mkPM 0 a1.succ
  let pm0b1 := mkPM 0 b1.succ
  let pm1 := mkPM a1.succ b1.succ
  let pm0a2 := mkPM 0 a2.succ
  let pm2 := mkPM a2.succ a2.succ
  fastBg2Pair nRows pm0a1 pm0b1 pm1 ++ fastBg2Pair nRows pm0a2 pm0a2 pm2

lemma siteJ1_comm {T_extra : ℕ} (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ)
    (p q : Fin (T_extra + 1)) :
    siteJ1 g φ p q = siteJ1 g φ q p := by
  ext x; unfold siteJ1; ring

lemma inChebTube_fastBg0Pair (nCols nRows padSh : ℕ) (b : Fin 4) (idx : Fin 5) :
    let pm0b := fastBuildPackedMat (cJ88_49 0 b.succ) (eJ88_49 0 b.succ) (l1Site88_49 0 b.succ)
      nCols nRows padSh
    let item := (fastBg0Pair nRows pm0b).getD idx.1 ([], 0)
    InChebTube 88 α49 item.1 item.2 (bgDensity g49 φ49 (42 + idx.1) 0 b.succ) := by
  intro pm0b
  have hw := inChebTube_W43_49 ⟨idx.1 + 1, by omega⟩
  have hget_w : W43_49_list.getD (idx.1 + 1) ([], 0) = W43_49_data ⟨idx.1 + 1, by omega⟩ := rfl
  have hv1 := inChebTube_fastApplyPM nCols nRows padSh
    (inChebTube_siteJ1_49 0 b.succ) (l1_siteJ1_49_bound 0 b.succ) hw
  rw [← hget_w] at hv1
  have hsc := inChebTube_fastTubeTrunc48 α49_pos
    (inChebTube_fastTubeScaleZ ((45 + idx.1 : ℕ) : ℤ) hv1)
  have hfn : (fun x => (((45 + idx.1 : ℕ) : ℤ) : ℝ) *
      conv0 (siteJ1 g49 φ49 0 b.succ)
        (conv0Pow (siteJ1 g49 φ49 0 0) (42 + (idx.1 + 1))) x) =
      bgDensity g49 φ49 (42 + idx.1) 0 b.succ := by
    ext x; unfold bgDensity
    simp only [Fin.cases_zero, Fin.cases_succ, Int.cast_natCast]
    have h1 : 42 + (idx.1 + 1) = 42 + idx.1 + 1 := by omega
    have h2 : 45 + idx.1 = 42 + idx.1 + 3 := by omega
    rw [h1, h2]
  rw [hfn] at hsc
  fin_cases idx <;> simpa [fastBg0Pair] using hsc

lemma inChebTube_fastBg2Pair (nCols nRows padSh : ℕ) (a b : Fin 4) (idx : Fin 5) :
    let pm0a := fastBuildPackedMat (cJ88_49 0 a.succ) (eJ88_49 0 a.succ) (l1Site88_49 0 a.succ)
      nCols nRows padSh
    let pm0b := fastBuildPackedMat (cJ88_49 0 b.succ) (eJ88_49 0 b.succ) (l1Site88_49 0 b.succ)
      nCols nRows padSh
    let pmab := fastBuildPackedMat (cJ88_49 a.succ b.succ) (eJ88_49 a.succ b.succ)
      (l1Site88_49 a.succ b.succ) nCols nRows padSh
    let item := (fastBg2Pair nRows pm0a pm0b pmab).getD idx.1 ([], 0)
    InChebTube 88 α49 item.1 item.2 (bgDensity g49 φ49 (42 + idx.1) a.succ b.succ) := by
  intro pm0a pm0b pmab
  have hw0 := inChebTube_W43_49 ⟨idx.1, by omega⟩
  have hw1 := inChebTube_W43_49 ⟨idx.1 + 1, by omega⟩
  have hget0 : W43_49_list.getD idx.1 ([], 0) = W43_49_data ⟨idx.1, by omega⟩ := rfl
  have hget1 : W43_49_list.getD (idx.1 + 1) ([], 0) = W43_49_data ⟨idx.1 + 1, by omega⟩ := rfl
  have hv1b := inChebTube_fastApplyPM nCols nRows padSh
    (inChebTube_siteJ1_49 0 b.succ) (l1_siteJ1_49_bound 0 b.succ) hw0
  rw [← hget0] at hv1b
  have hJa : InChebTube 88 α49 (cJ88_49 0 a.succ) (eJ88_49 0 a.succ) (siteJ1 g49 φ49 a.succ 0) := by
    rw [siteJ1_comm g49 φ49 a.succ 0]; exact inChebTube_siteJ1_49 0 a.succ
  have hl1a : (∫ u in (0 : ℝ)..α49, |siteJ1 g49 φ49 a.succ 0 u|) ≤
      (l1Site88_49 0 a.succ : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    rw [siteJ1_comm g49 φ49 a.succ 0]; exact l1_siteJ1_49_bound 0 a.succ
  have hv11 := inChebTube_fastApplyPM nCols nRows padSh hJa hl1a hv1b
  have hv2 := inChebTube_fastApplyPM nCols nRows padSh
    (inChebTube_siteJ1_49 a.succ b.succ) (l1_siteJ1_49_bound a.succ b.succ) hw1
  rw [← hget1] at hv2
  have hcomb := inChebTube_fastTubeTrunc48 α49_pos
    (inChebTube_fastTubeAddZ
      (inChebTube_fastTubeScaleZ ((45 + idx.1 : ℕ) : ℤ) hv2)
      (inChebTube_fastTubeScaleZ (((45 + idx.1) * (42 + idx.1 + 2) : ℕ) : ℤ) hv11))
  have hfn : (fun x =>
      (((45 + idx.1 : ℕ) : ℤ) : ℝ) *
        conv0 (siteJ1 g49 φ49 a.succ b.succ)
          (conv0Pow (siteJ1 g49 φ49 0 0) (42 + (idx.1 + 1))) x +
      ((((45 + idx.1) * (42 + idx.1 + 2) : ℕ) : ℤ) : ℝ) *
        conv0 (siteJ1 g49 φ49 a.succ 0)
          (conv0 (siteJ1 g49 φ49 0 b.succ)
            (conv0Pow (siteJ1 g49 φ49 0 0) (42 + idx.1))) x) =
      bgDensity g49 φ49 (42 + idx.1) a.succ b.succ := by
    ext x; unfold bgDensity
    simp only [Fin.cases_succ, Int.cast_natCast]
    have h1 : 42 + (idx.1 + 1) = 42 + idx.1 + 1 := by omega
    have h2 : 45 + idx.1 = 42 + idx.1 + 3 := by omega
    rw [h1, h2]
  rw [hfn] at hcomb
  fin_cases idx <;> simpa [fastBg2Pair] using hcomb


lemma getD_append_left5 {α : Type} {a b : List α} {i : ℕ} (hi : i < a.length) (d : α) :
    (a ++ b).getD i d = a.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

lemma getD_append_right5 {α : Type} {a b : List α} {i : ℕ} (hi : a.length ≤ i) (d : α) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp [List.getD, List.getElem?_append_right hi]

lemma getD_blocks2_eq {α : Type} {x0 x1 y0 y1 : List α}
    (hx0 : x0.length = 5) (hy0 : y0.length = 5)
    (h : x0 ++ x1 = y0 ++ y1) (d : α) (idx : Fin 5) :
    x0.getD idx.1 d = y0.getD idx.1 d ∧ x1.getD idx.1 d = y1.getD idx.1 d := by
  have hlt_x : idx.1 < x0.length := by rw [hx0]; exact idx.2
  have hlt_y : idx.1 < y0.length := by rw [hy0]; exact idx.2
  have hle_x : x0.length ≤ 5 + idx.1 := by rw [hx0]; omega
  have hle_y : y0.length ≤ 5 + idx.1 := by rw [hy0]; omega
  constructor
  · have e1 := getD_append_left5 (b := x1) hlt_x d
    have e2 := getD_append_left5 (b := y1) hlt_y d
    rw [← e1, ← e2, h]
  · have e1 := getD_append_right5 (b := x1) hle_x d
    have e2 := getD_append_right5 (b := y1) hle_y d
    simp only [hx0, hy0, Nat.add_sub_cancel_left] at e1 e2
    rw [← e1, ← e2, h]

lemma getD_blocks4_eq {α : Type} {x0 x1 x2 x3 y0 y1 y2 y3 : List α}
    (hx0 : x0.length = 5) (hx1 : x1.length = 5) (hx2 : x2.length = 5)
    (hy0 : y0.length = 5) (hy1 : y1.length = 5) (hy2 : y2.length = 5)
    (h : x0 ++ x1 ++ x2 ++ x3 = y0 ++ y1 ++ y2 ++ y3) (d : α) (idx : Fin 5) :
    x0.getD idx.1 d = y0.getD idx.1 d ∧
    x1.getD idx.1 d = y1.getD idx.1 d ∧
    x2.getD idx.1 d = y2.getD idx.1 d ∧
    x3.getD idx.1 d = y3.getD idx.1 d := by
  have hlen_x01 : (x0 ++ x1).length = 10 := by simp [hx0, hx1]
  have hlen_y01 : (y0 ++ y1).length = 10 := by simp [hy0, hy1]
  have hlen_x012 : (x0 ++ x1 ++ x2).length = 15 := by simp [hx0, hx1, hx2]
  have hlen_y012 : (y0 ++ y1 ++ y2).length = 15 := by simp [hy0, hy1, hy2]
  have p3 : x3.getD idx.1 d = y3.getD idx.1 d := by
    have e1 := getD_append_right5 (a := x0 ++ x1 ++ x2) (b := x3) (i := 15 + idx.1) (by rw [hlen_x012]; omega) d
    have e2 := getD_append_right5 (a := y0 ++ y1 ++ y2) (b := y3) (i := 15 + idx.1) (by rw [hlen_y012]; omega) d
    simp only [hlen_x012, hlen_y012, Nat.add_sub_cancel_left] at e1 e2
    rw [← e1, ← e2, h]
  have p2 : x2.getD idx.1 d = y2.getD idx.1 d := by
    have l1 := getD_append_left5 (a := x0 ++ x1 ++ x2) (b := x3) (i := 10 + idx.1) (by rw [hlen_x012]; omega) d
    have l2 := getD_append_left5 (a := y0 ++ y1 ++ y2) (b := y3) (i := 10 + idx.1) (by rw [hlen_y012]; omega) d
    have r1 := getD_append_right5 (a := x0 ++ x1) (b := x2) (i := 10 + idx.1) (by rw [hlen_x01]; omega) d
    have r2 := getD_append_right5 (a := y0 ++ y1) (b := y2) (i := 10 + idx.1) (by rw [hlen_y01]; omega) d
    simp only [hlen_x01, hlen_y01, Nat.add_sub_cancel_left] at r1 r2
    rw [← r1, ← l1, h, l2, r2]
  have p1 : x1.getD idx.1 d = y1.getD idx.1 d := by
    have l1 := getD_append_left5 (a := x0 ++ x1 ++ x2) (b := x3) (i := 5 + idx.1) (by rw [hlen_x012]; omega) d
    have l2 := getD_append_left5 (a := y0 ++ y1 ++ y2) (b := y3) (i := 5 + idx.1) (by rw [hlen_y012]; omega) d
    have m1 := getD_append_left5 (a := x0 ++ x1) (b := x2) (i := 5 + idx.1) (by rw [hlen_x01]; omega) d
    have m2 := getD_append_left5 (a := y0 ++ y1) (b := y2) (i := 5 + idx.1) (by rw [hlen_y01]; omega) d
    have r1 := getD_append_right5 (a := x0) (b := x1) (i := 5 + idx.1) (by rw [hx0]; omega) d
    have r2 := getD_append_right5 (a := y0) (b := y1) (i := 5 + idx.1) (by rw [hy0]; omega) d
    simp only [hx0, hy0, Nat.add_sub_cancel_left] at r1 r2
    rw [← r1, ← m1, ← l1, h, l2, m2, r2]
  have p0 : x0.getD idx.1 d = y0.getD idx.1 d := by
    have l1 := getD_append_left5 (a := x0 ++ x1 ++ x2) (b := x3) (i := idx.1) (by rw [hlen_x012]; omega) d
    have l2 := getD_append_left5 (a := y0 ++ y1 ++ y2) (b := y3) (i := idx.1) (by rw [hlen_y012]; omega) d
    have m1 := getD_append_left5 (a := x0 ++ x1) (b := x2) (i := idx.1) (by rw [hlen_x01]; omega) d
    have m2 := getD_append_left5 (a := y0 ++ y1) (b := y2) (i := idx.1) (by rw [hlen_y01]; omega) d
    have r1 := getD_append_left5 (a := x0) (b := x1) (i := idx.1) (by rw [hx0]; exact idx.2) d
    have r2 := getD_append_left5 (a := y0) (b := y1) (i := idx.1) (by rw [hy0]; exact idx.2) d
    rw [← r1, ← m1, ← l1, h, l2, m2, r2]
  exact ⟨p0, p1, p2, p3⟩

end TruthMines.UnconditionalPrimeGaps
