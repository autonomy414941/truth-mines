import TruthMines.UnconditionalPrimeGaps.Probe12SurrogateSoundnessA1

/-!
# Soundness Part A2: 1D `BSInt` Chebyshev Tube Algebra (`InBSTubeZ` & `InBSTube1D`)
-/

set_option autoImplicit false

namespace TruthMines.UnconditionalPrimeGaps

open MeasureTheory Set

noncomputable section

local elab "kernel_rfl_lhs" e:term : term => do
  let lhs ← Lean.Elab.Term.elabTerm e none
  Lean.Meta.mkAppM ``Eq.refl #[lhs]

@[simp] lemma fOptBind_bsForceTube1DOpt_fst_map (t : List BSInt × Nat) :
    (fOptBind (bsForceTube1DOpt t) ([], 0) fun r => r).1.map toIntBS = t.1.map toIntBS := by
  rcases bsForceTube1DOpt_spec t with ⟨t', ht', h1, _⟩
  rw [ht']; exact h1

@[simp] lemma fOptBind_bsForceTube1DOpt_snd (t : List BSInt × Nat) :
    (fOptBind (bsForceTube1DOpt t) ([], 0) fun r => r).2 = t.2 := by
  rcases bsForceTube1DOpt_spec t with ⟨t', ht', _, h2⟩
  rw [ht']; exact h2

lemma le_ceil_mul_div {a D : ℕ} (hD : 0 < D) :
    a ≤ ((a + D - 1) / D) * D := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  · have h1 := Nat.div_add_mod (a + D - 1) D
    have h2 := Nat.mod_lt (a + D - 1) hD
    rw [Nat.mul_comm] at h1
    omega

/-! ## Section 4: 1D `BSInt` Chebyshev Tube Algebra (`InBSTubeZ` & `InBSTube1D`) -/

/-- Unit-interval `[-1, 1]` Chebyshev tube predicate for `(cs, e) : List BSInt × Nat` at scale `2^{-S}`. -/
def InBSTubeZ (S : ℕ) (t : List BSInt × Nat) (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
    |g z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z| ≤ (t.2 : ℝ) * ((2 : ℝ)⁻¹ ^ S)

/-- Scaled `[0, γ]` Chebyshev tube predicate for `(cs, e) : List BSInt × Nat` at scale `2^{-S}`. -/
def InBSTube1D (S : ℕ) (γ : ℝ) (t : List BSInt × Nat) (f : ℝ → ℝ) : Prop :=
  InChebTube S γ (t.1.map toIntBS) t.2 f

lemma InBSTube1D.toZ {S : ℕ} {γ : ℝ} {t : List BSInt × Nat} {f : ℝ → ℝ}
    (hγ : 0 < γ) (h : InBSTube1D S γ t f) :
    InBSTubeZ S t (fun z => f (γ * (z + 1) / 2)) := by
  refine ⟨h.1.comp ((continuous_const.mul (continuous_id.add continuous_const)).div_const 2),
    fun z hz1 hz2 => ?_⟩
  have hx0 : 0 ≤ γ * (z + 1) / 2 := by
    have : 0 ≤ z + 1 := by linarith
    positivity
  have hx1 : γ * (z + 1) / 2 ≤ γ := by
    have : z + 1 ≤ 2 := by linarith
    nlinarith
  have hpt := h.2 (γ * (z + 1) / 2) ⟨hx0, hx1⟩
  unfold evalChebScaled at hpt
  have hz_eq : 2 * ((γ * (z + 1) / 2) / γ) - 1 = z := by field_simp [hγ.ne']; ring
  rwa [hz_eq] at hpt

lemma InBSTubeZ.to1D {S : ℕ} {γ : ℝ} {t : List BSInt × Nat} {g f : ℝ → ℝ}
    (hγ : 0 < γ) (h : InBSTubeZ S t g) (hf : Continuous f)
    (heq : ∀ x ∈ Icc 0 γ, f x = g (2 * (x / γ) - 1)) :
    InBSTube1D S γ t f := by
  refine ⟨hf, fun x hx => ?_⟩
  set z := 2 * (x / γ) - 1
  have hz1 : -1 ≤ z := by have : 0 ≤ x / γ := div_nonneg hx.1 hγ.le; linarith
  have hz2 : z ≤ 1 := by have : x / γ ≤ 1 := (div_le_one hγ).mpr hx.2; linarith
  rw [heq x hx]
  exact h.2 z hz1 hz2

lemma InBSTubeZ.zero (S : ℕ) : InBSTubeZ S ([], 0) (fun _ => 0) :=
  ⟨continuous_const, fun _ _ _ => by simp [evalChebZ]⟩

lemma InBSTubeZ.const88 : InBSTubeZ 88 ([.pos bsP2_88], 0) (fun _ => 1) := by
  refine ⟨continuous_const, fun z _ _ => ?_⟩
  rw [bsP2_88_eq]
  simp only [List.map_cons, List.map_nil, toIntBS_pos, evalChebZ, evalChebAux, chebT_zero]
  norm_num

lemma InBSTubeZ.of_poly (S : ℕ) (cs : List BSInt) :
    InBSTubeZ S (cs, 0) (fun z => ((2 : ℝ)⁻¹ ^ S) * evalChebZ (cs.map toIntBS) z) :=
  ⟨continuous_const.mul (continuous_evalChebAux 0 (cs.map toIntBS)),
    fun _ _ _ => by simp⟩

lemma InBSTubeZ.congr {S : ℕ} {t : List BSInt × Nat} {g1 g2 : ℝ → ℝ}
    (h : InBSTubeZ S t g1) (hc : Continuous g2)
    (heq : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → g2 z = g1 z) :
    InBSTubeZ S t g2 :=
  ⟨hc, fun z hz1 hz2 => by rw [heq z hz1 hz2]; exact h.2 z hz1 hz2⟩

lemma InBSTubeZ.mono_eps {S : ℕ} {cs : List BSInt} {e1 e2 : ℕ} {g : ℝ → ℝ}
    (h : InBSTubeZ S (cs, e1) g) (hle : e1 ≤ e2) :
    InBSTubeZ S (cs, e2) g :=
  ⟨h.1, fun z hz1 hz2 => (h.2 z hz1 hz2).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity))⟩

lemma InBSTubeZ.sup_le {S : ℕ} {t : List BSInt × Nat} {g : ℝ → ℝ}
    (h : InBSTubeZ S t g) {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    |g z| ≤ ((bsL1 t.1 + t.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
  have hpoly : |((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z| ≤
      (bsL1 t.1 : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S), mul_comm, bsL1_eq]
    exact mul_le_mul_of_nonneg_right (abs_evalChebZ_le_l1 hz1 hz2) (by positivity)
  have htri : |g z| ≤ |((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z| +
      |g z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z| := by
    have : g z = ((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z +
        (g z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (t.1.map toIntBS) z) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  rw [Nat.cast_add, add_mul]
  exact htri.trans (add_le_add hpoly (h.2 z hz1 hz2))

lemma InBSTubeZ.add {S : ℕ} {t1 t2 : List BSInt × Nat} {g1 g2 : ℝ → ℝ}
    (h1 : InBSTubeZ S t1 g1) (h2 : InBSTubeZ S t2 g2) :
    InBSTubeZ S (bsTubeAdd t1 t2) (fun z => g1 z + g2 z) := by
  rcases t1 with ⟨c1, e1⟩; rcases t2 with ⟨c2, e2⟩
  unfold bsTubeAdd
  refine ⟨h1.1.add h2.1, fun z hz1 hz2 => ?_⟩
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.add_eq]
  rw [bsVecAdd_map, evalChebZ_chebAddZ]
  have hsplit : (g1 z + g2 z) - ((2 : ℝ)⁻¹ ^ S) *
      (evalChebZ (c1.map toIntBS) z + evalChebZ (c2.map toIntBS) z) =
      (g1 z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c1.map toIntBS) z) +
      (g2 z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c2.map toIntBS) z) := by ring
  rw [hsplit, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1.2 z hz1 hz2) (h2.2 z hz1 hz2))

lemma InBSTubeZ.scale {S : ℕ} (k : BSInt) {t : List BSInt × Nat} {g : ℝ → ℝ}
    (h : InBSTubeZ S t g) :
    InBSTubeZ S (bsTubeScale k t) (fun z => (toIntBS k : ℝ) * g z) := by
  rcases t with ⟨c, e⟩
  unfold bsTubeScale
  refine ⟨continuous_const.mul h.1, fun z hz1 hz2 => ?_⟩
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.mul_eq]
  rw [bsVecScale_map, evalChebZ_chebScaleZ]
  have hpull : (toIntBS k : ℝ) * g z - ((2 : ℝ)⁻¹ ^ S) *
      ((toIntBS k : ℝ) * evalChebZ (c.map toIntBS) z) =
      (toIntBS k : ℝ) * (g z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c.map toIntBS) z) := by ring
  rw [hpull, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, natAbs_toIntBS, Int.cast_natCast,
    Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 z hz1 hz2) (Nat.cast_nonneg _)

lemma InBSTubeZ.sub {S : ℕ} {t1 t2 : List BSInt × Nat} {g1 g2 : ℝ → ℝ}
    (h1 : InBSTubeZ S t1 g1) (h2 : InBSTubeZ S t2 g2) :
    InBSTubeZ S (bsTubeSub t1 t2) (fun z => g1 z - g2 z) := by
  unfold bsTubeSub
  refine (h1.add (h2.scale (.neg 1))).congr (h1.1.sub h2.1) (fun z _ _ => ?_)
  rw [toIntBS_neg]; push_cast; ring

lemma InBSTubeZ.divNat {S : ℕ} {den : ℕ} (hden : 0 < den)
    {t : List BSInt × Nat} {g : ℝ → ℝ} (h : InBSTubeZ S t g) :
    InBSTubeZ S (bsTubeDivNat den t) (fun z => g z / (den : ℝ)) := by
  have h1d : InChebTube S 2 (t.1.map toIntBS) t.2 (fun x => g (2 * (x / 2) - 1)) := by
    refine ⟨h.1.comp ((continuous_const.mul (continuous_id.div_const 2)).sub continuous_const),
      fun x hx => ?_⟩
    rcases hx with ⟨hx1, hx2⟩
    exact h.2 (2 * (x / 2) - 1) (by linarith) (by linarith)
  have hdiv := h1d.divInt (by norm_num : (0 : ℝ) < 2) 1 hden
  rcases t with ⟨cs, e⟩
  unfold bsTubeDivNat
  refine ⟨h.1.div_const (den : ℝ), fun z hz1 hz2 => ?_⟩
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.add_eq]
  have hx : z + 1 ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hpt := hdiv.2 (z + 1) hx
  unfold evalChebScaled at hpt
  try dsimp only at hpt
  have hz_eq : 2 * ((z + 1) / 2) - 1 = z := by ring
  rw [hz_eq] at hpt
  rw [bsDivList_map, bsCeilDiv_eq, toIntBS_pos, Nat.cast_one]
  have hlen : (cs.map toIntBS).length = cs.length := List.length_map _
  have h1mul : (1 : ℤ).natAbs * e = e := by simp
  rw [hlen, h1mul] at hpt
  have hdiv_eq : ((1 : ℤ) : ℝ) / (den : ℝ) * g z = g z / (den : ℝ) := by ring
  rwa [hdiv_eq] at hpt

lemma InBSTubeZ.trunc {S : ℕ} (nKeep : ℕ) {t : List BSInt × Nat} {g : ℝ → ℝ}
    (h : InBSTubeZ S t g) :
    InBSTubeZ S (bsTubeTrunc nKeep t) g := by
  have h1d : InChebTube (S + 0) 2 (t.1.map toIntBS) t.2 (fun x => g (2 * (x / 2) - 1)) := by
    refine ⟨h.1.comp ((continuous_const.mul (continuous_id.div_const 2)).sub continuous_const),
      fun x hx => h.2 (2 * (x / 2) - 1) (by linarith [hx.1]) (by linarith [hx.2])⟩
  rcases t with ⟨cs, e⟩
  set cLo := bsNormList (bsListTake nKeep cs)
  have hsh := h1d.shiftDown (by norm_num : (0 : ℝ) < 2) S 0 (cLo.map toIntBS)
  unfold bsTubeTrunc
  refine ⟨h.1, fun z hz1 hz2 => ?_⟩
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd]
  have hpt := hsh.2 (z + 1) ⟨by linarith, by linarith⟩
  unfold evalChebScaled at hpt
  try dsimp only at hpt
  have hz_eq : 2 * ((z + 1) / 2) - 1 = z := by ring
  rw [hz_eq] at hpt
  rw [bsShiftDownErr_eq]
  simpa [cLo] using hpt

lemma InBSTubeZ.evalAtEnd {S : ℕ} {t : List BSInt × Nat} {g : ℝ → ℝ}
    (h : InBSTubeZ S t g) :
    InBSTubeZ S (bsTubeEvalAtEnd t) (fun _ => g 1) := by
  rcases t with ⟨cs, e⟩
  unfold bsTubeEvalAtEnd
  refine ⟨continuous_const, fun z _ _ => ?_⟩
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd]
  simp only [List.map_cons, List.map_nil, toIntBS_bsNorm, toIntBS_bsSum,
    evalChebZ, evalChebAux, chebT_zero, mul_one, add_zero]
  have h1 := h.2 1 (by norm_num) le_rfl
  rwa [evalChebZ_at_one] at h1

lemma chebT_neg_pair (k : ℕ) (z : ℝ) :
    chebT k (-z) = (-1 : ℝ) ^ k * chebT k z ∧
    chebT (k + 1) (-z) = (-1 : ℝ) ^ (k + 1) * chebT (k + 1) z := by
  induction k with
  | zero => simp [chebT]
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [chebT_add_two, chebT_add_two, ih.1, ih.2, pow_succ, pow_succ]
      ring

lemma chebT_neg (k : ℕ) (z : ℝ) : chebT k (-z) = (-1 : ℝ) ^ k * chebT k z :=
  (chebT_neg_pair k z).1

lemma bsRevAlt_cons (neg : Bool) (c : BSInt) (cs : List BSInt) :
    bsRevAlt neg (c :: cs) = (if neg then bsNeg c else c) :: bsRevAlt (!neg) cs := by
  cases neg <;> rfl

lemma evalChebAux_bsRevAlt (z : ℝ) :
    ∀ (cs : List BSInt) (k : ℕ) (neg : Bool),
      ((if neg then (-1 : ℝ) else 1) = (-1 : ℝ) ^ k) →
      evalChebAux k ((bsRevAlt neg cs).map toIntBS) z =
        evalChebAux k (cs.map toIntBS) (-z)
  | [], _, _, _ => rfl
  | c :: cs, k, neg, hneg => by
      rw [bsRevAlt_cons]
      simp only [List.map_cons, evalChebAux, chebT_neg k z]
      have hnxt : (if (!neg) then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (k + 1) := by
        rw [pow_succ, ← hneg]; cases neg <;> norm_num
      rw [evalChebAux_bsRevAlt z cs (k + 1) (!neg) hnxt]
      cases neg with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hneg ⊢
          rw [← hneg]; ring
      | true =>
          simp only [↓reduceIte] at hneg ⊢
          rw [toIntBS_bsNeg, Int.cast_neg, ← hneg]; ring

lemma InBSTubeZ.revExact {S : ℕ} {t : List BSInt × Nat} {g : ℝ → ℝ}
    (h : InBSTubeZ S t g) :
    InBSTubeZ S (bsTubeRevExact t) (fun z => g (-z)) := by
  rcases t with ⟨cs, e⟩
  unfold bsTubeRevExact
  refine ⟨h.1.comp continuous_neg, fun z hz1 hz2 => ?_⟩
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd]
  unfold evalChebZ
  rw [evalChebAux_bsRevAlt z cs 0 false (by norm_num)]
  exact h.2 (-z) (by linarith) (by linarith)

/-! ### `bsTakeDivTailL1Gen`, `bsTubeMul88*`, `bsTubeMul44To88Pre` & `bsTubeAddMul88ScalarPre` -/

lemma evalChebAux_append_pub (ys : List ℤ) (z : ℝ) :
    ∀ (xs : List ℤ) (j : ℕ),
      evalChebAux j (xs ++ ys) z = evalChebAux j xs z + evalChebAux (j + xs.length) ys z
  | [], j => by simp [evalChebAux]
  | x :: xs, j => by
      simp only [List.cons_append, List.length_cons, evalChebAux,
        evalChebAux_append_pub ys z xs (j + 1)]
      have hk : j + 1 + xs.length = j + (xs.length + 1) := by omega
      rw [hk]; ring

lemma abs_evalChebAux_le_l1 {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ∀ (cs : List ℤ) (k : ℕ), |evalChebAux k cs z| ≤ (chebL1Nat cs : ℝ)
  | [], _ => by simp [evalChebAux, chebL1Nat]
  | c :: cs, k => by
      simp only [evalChebAux, chebL1Nat, Nat.cast_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_evalChebAux_le_l1 hz1 hz2 cs (k + 1)))
      rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      calc (c.natAbs : ℝ) * |chebT k z| ≤ (c.natAbs : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (abs_chebT_le_one hz1 hz2 k) (Nat.cast_nonneg _)
        _ = (c.natAbs : ℝ) := mul_one _

lemma bsTakeDivTailL1Gen_loop_spec {shNat : ℕ} (hsh : 0 < shNat)
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ∀ (cs : List BSInt) (k : ℕ) (accLo : List BSInt) (remAcc : ℕ),
      let res := bsTakeDivTailL1Gen shNat k cs accLo remAcc
      remAcc ≤ res.2 ∧
      |((shNat : ℝ) * evalChebZ (accLo.reverse.map toIntBS) z +
          evalChebAux accLo.length (cs.map toIntBS) z) -
        (shNat : ℝ) * evalChebZ (res.1.map toIntBS) z| ≤ (res.2 : ℝ) - (remAcc : ℝ)
  | [], _, accLo, remAcc => by
      dsimp [bsTakeDivTailL1Gen]
      rw [bsRevPlain_eq, List.append_nil]
      simp
  | x :: cs, 0, accLo, remAcc => by
      have hstep0 : bsTakeDivTailL1Gen shNat 0 (x :: cs) accLo remAcc =
          (bsRevPlain accLo [], remAcc + bsL1 (x :: cs)) := rfl
      dsimp only; rw [hstep0]; dsimp only
      rw [bsRevPlain_eq, List.append_nil]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      have hsub : ((shNat : ℝ) * evalChebZ (accLo.reverse.map toIntBS) z +
          evalChebAux accLo.length ((x :: cs).map toIntBS) z) -
          (shNat : ℝ) * evalChebZ (accLo.reverse.map toIntBS) z =
          evalChebAux accLo.length ((x :: cs).map toIntBS) z := by ring
      rw [hsub, Nat.cast_add, add_sub_cancel_left, bsL1_eq]
      exact abs_evalChebAux_le_l1 hz1 hz2 ((x :: cs).map toIntBS) accLo.length
  | .pos a :: cs, k + 1, accLo, remAcc => by
      set q := a / shNat
      set r := a % shNat
      have hmk : bsMkPos q = .pos q := by cases q <;> rfl
      have hstep_pos : bsTakeDivTailL1Gen shNat (k + 1) (.pos a :: cs) accLo remAcc =
          bsTakeDivTailL1Gen shNat k cs (.pos q :: accLo) (remAcc + r) := by
        change (match bsMkPos q, bsForceNatOpt (Nat.add remAcc r) with
          | .pos v, some rem' => bsTakeDivTailL1Gen shNat k cs (bsConsStrict (.pos v) accLo) rem'
          | _, _ => ([], 0)) = _
        rw [hmk, bsForceNatOpt_eq]
        dsimp only
        rw [bsConsStrict_eq, Nat.add_eq]
      dsimp only; rw [hstep_pos]
      rcases bsTakeDivTailL1Gen_loop_spec hsh hz1 hz2 cs k (.pos q :: accLo) (remAcc + r) with
        ⟨hle, hih⟩
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) hle, ?_⟩
      have hrev : evalChebZ ((BSInt.pos q :: accLo).reverse.map toIntBS) z =
          evalChebZ (accLo.reverse.map toIntBS) z + (q : ℝ) * chebT accLo.length z := by
        rw [List.reverse_cons, List.map_append, evalChebZ, evalChebAux_append_pub]
        simp [evalChebZ, evalChebAux]
      have hdiv : (a : ℝ) - (shNat : ℝ) * (q : ℝ) = (r : ℝ) := by
        have := Nat.div_add_mod a shNat
        have hR : (shNat : ℝ) * (q : ℝ) + (r : ℝ) = (a : ℝ) := by exact_mod_cast this
        linarith
      have hstep : |((a : ℝ) - (shNat : ℝ) * (q : ℝ)) * chebT accLo.length z| ≤ (r : ℝ) := by
        rw [hdiv, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        calc (r : ℝ) * |chebT accLo.length z| ≤ (r : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (abs_chebT_le_one hz1 hz2 _) (Nat.cast_nonneg r)
          _ = (r : ℝ) := mul_one _
      set res := bsTakeDivTailL1Gen shNat k cs (.pos q :: accLo) (remAcc + r)
      have hsplit : ((shNat : ℝ) * evalChebZ (accLo.reverse.map toIntBS) z +
          evalChebAux accLo.length ((BSInt.pos a :: cs).map toIntBS) z) -
          (shNat : ℝ) * evalChebZ (res.1.map toIntBS) z =
          (((a : ℝ) - (shNat : ℝ) * (q : ℝ)) * chebT accLo.length z) +
          (((shNat : ℝ) * evalChebZ ((BSInt.pos q :: accLo).reverse.map toIntBS) z +
            evalChebAux (BSInt.pos q :: accLo).length (cs.map toIntBS) z) -
            (shNat : ℝ) * evalChebZ (res.1.map toIntBS) z) := by
        rw [hrev]; simp only [List.map_cons, List.length_cons, evalChebAux, toIntBS_pos, Int.cast_natCast]; ring
      rw [hsplit]
      have htri := (abs_add_le _ _).trans (add_le_add hstep hih)
      rw [Nat.cast_add] at htri
      linarith
  | .neg 0 :: cs, k + 1, accLo, remAcc => by
      have hstep_n0 : bsTakeDivTailL1Gen shNat (k + 1) (.neg 0 :: cs) accLo remAcc =
          bsTakeDivTailL1Gen shNat k cs (.pos 0 :: accLo) remAcc := by
        change bsTakeDivTailL1Gen shNat k cs (bsConsStrict (.pos 0) accLo) remAcc = _
        rw [bsConsStrict_eq]
      dsimp only; rw [hstep_n0]
      rcases bsTakeDivTailL1Gen_loop_spec hsh hz1 hz2 cs k (.pos 0 :: accLo) remAcc with
        ⟨hle, hih⟩
      refine ⟨hle, ?_⟩
      have hrev : evalChebZ ((BSInt.pos 0 :: accLo).reverse.map toIntBS) z =
          evalChebZ (accLo.reverse.map toIntBS) z := by
        rw [List.reverse_cons, List.map_append, evalChebZ, evalChebAux_append_pub]
        simp [evalChebZ, evalChebAux]
      have heq : evalChebAux accLo.length ((BSInt.neg 0 :: cs).map toIntBS) z =
          evalChebAux (BSInt.pos 0 :: accLo).length (cs.map toIntBS) z := by
        dsimp [evalChebAux]; simp [toIntBS_neg]
      rw [heq, ← hrev]
      exact hih
  | .neg (a' + 1) :: cs, k + 1, accLo, remAcc => by
      set a := a' + 1
      set q := (a + shNat - 1) / shNat
      set r := q * shNat - a
      have hqa : a ≤ q * shNat := le_ceil_mul_div hsh
      have hv_step :
          ∃ v : BSInt,
            toIntBS v = -(q : ℤ) ∧
            bsTakeDivTailL1Gen shNat (k + 1) (.neg a :: cs) accLo remAcc =
              bsTakeDivTailL1Gen shNat k cs (v :: accLo) (remAcc + r) := by
        cases hneg : bsMkNeg q with
        | pos w =>
            refine ⟨.pos w, ?_, ?_⟩
            · have hv := toIntBS_bsMkNeg q; rw [hneg] at hv; exact hv
            · change (match bsMkNeg q, bsForceNatOpt (Nat.add remAcc r) with
                | .pos v, some rem' => bsTakeDivTailL1Gen shNat k cs (bsConsStrict (.pos v) accLo) rem'
                | .neg v, some rem' => bsTakeDivTailL1Gen shNat k cs (bsConsStrict (.neg v) accLo) rem'
                | _, _ => ([], 0)) = _
              rw [hneg, bsForceNatOpt_eq]; dsimp only; rw [bsConsStrict_eq, Nat.add_eq]
        | neg w =>
            refine ⟨.neg w, ?_, ?_⟩
            · have hv := toIntBS_bsMkNeg q; rw [hneg] at hv; exact hv
            · change (match bsMkNeg q, bsForceNatOpt (Nat.add remAcc r) with
                | .pos v, some rem' => bsTakeDivTailL1Gen shNat k cs (bsConsStrict (.pos v) accLo) rem'
                | .neg v, some rem' => bsTakeDivTailL1Gen shNat k cs (bsConsStrict (.neg v) accLo) rem'
                | _, _ => ([], 0)) = _
              rw [hneg, bsForceNatOpt_eq]; dsimp only; rw [bsConsStrict_eq, Nat.add_eq]
      rcases hv_step with ⟨v, hv_int, hstep_eq⟩
      dsimp only
      rw [hstep_eq]
      rcases bsTakeDivTailL1Gen_loop_spec hsh hz1 hz2 cs k (v :: accLo) (remAcc + r) with
        ⟨hle, hih⟩
      refine ⟨Nat.le_trans (Nat.le_add_right _ _) hle, ?_⟩
      have hrev : evalChebZ ((v :: accLo).reverse.map toIntBS) z =
          evalChebZ (accLo.reverse.map toIntBS) z + (toIntBS v : ℝ) * chebT accLo.length z := by
        rw [List.reverse_cons, List.map_append, evalChebZ, evalChebAux_append_pub]
        simp [evalChebZ, evalChebAux]
      have hdiv : (toIntBS (.neg a) : ℝ) - (shNat : ℝ) * (toIntBS v : ℝ) = (r : ℝ) := by
        rw [toIntBS_neg, hv_int, Int.cast_neg, Int.cast_natCast, Int.cast_neg, Int.cast_natCast]
        have hrR : (r : ℝ) = (q : ℝ) * (shNat : ℝ) - (a : ℝ) := by
          dsimp [r]; rw [Nat.cast_sub hqa, Nat.cast_mul]
        linarith
      have hstep : |((toIntBS (.neg a) : ℝ) - (shNat : ℝ) * (toIntBS v : ℝ)) *
          chebT accLo.length z| ≤ (r : ℝ) := by
        rw [hdiv, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        calc (r : ℝ) * |chebT accLo.length z| ≤ (r : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (abs_chebT_le_one hz1 hz2 _) (Nat.cast_nonneg r)
          _ = (r : ℝ) := mul_one _
      set res := bsTakeDivTailL1Gen shNat k cs (v :: accLo) (remAcc + r)
      have hsplit : ((shNat : ℝ) * evalChebZ (accLo.reverse.map toIntBS) z +
          evalChebAux accLo.length ((BSInt.neg a :: cs).map toIntBS) z) -
          (shNat : ℝ) * evalChebZ (res.1.map toIntBS) z =
          (((toIntBS (.neg a) : ℝ) - (shNat : ℝ) * (toIntBS v : ℝ)) * chebT accLo.length z) +
          (((shNat : ℝ) * evalChebZ ((v :: accLo).reverse.map toIntBS) z +
            evalChebAux (v :: accLo).length (cs.map toIntBS) z) -
            (shNat : ℝ) * evalChebZ (res.1.map toIntBS) z) := by
        rw [hrev]; simp only [List.map_cons, List.length_cons, evalChebAux]; ring
      rw [hsplit]
      have htri := (abs_add_le _ _).trans (add_le_add hstep hih)
      rw [Nat.cast_add] at htri
      linarith

theorem abs_evalChebZ_bsTakeDivTailL1Gen {shNat : ℕ} (hsh : 0 < shNat)
    (k : ℕ) (cs : List BSInt) {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    let res := bsTakeDivTailL1Gen shNat k cs [] 0
    |evalChebZ (cs.map toIntBS) z - (shNat : ℝ) * evalChebZ (res.1.map toIntBS) z| ≤
      (res.2 : ℝ) := by
  have h := (bsTakeDivTailL1Gen_loop_spec hsh hz1 hz2 cs k [] 0).2
  simp only [List.reverse_nil, List.map_nil, List.length_nil] at h
  have h0 : evalChebZ [] z = 0 := rfl
  rw [h0, mul_zero, zero_add, Nat.cast_zero, sub_zero] at h
  exact h

lemma mul_shift_tube_bound {S sh : ℕ} {g1 g2 : ℝ → ℝ}
    {c1 c2 c12 cLo : List BSInt} {e1 e2 remL1 : ℕ} {z : ℝ}
    (hz1 : -1 ≤ z) (hz2 : z ≤ 1)
    (h1 : |g1 z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c1.map toIntBS) z| ≤ (e1 : ℝ) * ((2 : ℝ)⁻¹ ^ S))
    (h2 : |g2 z - ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c2.map toIntBS) z| ≤ (e2 : ℝ) * ((2 : ℝ)⁻¹ ^ S))
    (hsup2 : |g2 z| ≤ ((bsL1 c2 + e2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ S))
    (hmul : evalChebZ (c12.map toIntBS) z =
      2 * (evalChebZ (c1.map toIntBS) z * evalChebZ (c2.map toIntBS) z))
    (htake : |evalChebZ (c12.map toIntBS) z -
      ((2 ^ sh : ℕ) : ℝ) * evalChebZ (cLo.map toIntBS) z| ≤ (remL1 : ℝ))
    (hS : 2 * S + 1 = 88 + sh) :
    |g1 z * g2 z - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cLo.map toIntBS) z| ≤
      (ceilDivNat (2 * (e1 * (bsL1 c2 + e2) + bsL1 c1 * e2) + remL1) (2 ^ sh) : ℝ) *
        ((2 : ℝ)⁻¹ ^ 88) := by
  set P1 := ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c1.map toIntBS) z
  set P2 := ((2 : ℝ)⁻¹ ^ S) * evalChebZ (c2.map toIntBS) z
  have hP1 : |P1| ≤ (bsL1 c1 : ℝ) * ((2 : ℝ)⁻¹ ^ S) := by
    dsimp [P1]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ S), mul_comm, bsL1_eq]
    exact mul_le_mul_of_nonneg_right (abs_evalChebZ_le_l1 hz1 hz2) (by positivity)
  have hpert : |g1 z * g2 z - P1 * P2| ≤
      ((2 * (e1 * (bsL1 c2 + e2) + bsL1 c1 * e2) : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * S + 1)) := by
    have hsplit : g1 z * g2 z - P1 * P2 = (g1 z - P1) * g2 z + P1 * (g2 z - P2) := by ring
    rw [hsplit]
    have ha : |(g1 z - P1) * g2 z| ≤
        ((e1 * (bsL1 c2 + e2) : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * S)) := by
      rw [abs_mul, two_mul, pow_add, Nat.cast_mul]
      calc |g1 z - P1| * |g2 z|
          ≤ ((e1 : ℝ) * (2 : ℝ)⁻¹ ^ S) * (((bsL1 c2 + e2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ S) :=
            mul_le_mul h1 hsup2 (abs_nonneg _) (by positivity)
        _ = ((e1 : ℝ) * ((bsL1 c2 + e2 : ℕ) : ℝ)) * ((2 : ℝ)⁻¹ ^ S * (2 : ℝ)⁻¹ ^ S) := by ring
    have hb : |P1 * (g2 z - P2)| ≤
        ((bsL1 c1 * e2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * S)) := by
      rw [abs_mul, two_mul, pow_add, Nat.cast_mul]
      calc |P1| * |g2 z - P2|
          ≤ ((bsL1 c1 : ℝ) * (2 : ℝ)⁻¹ ^ S) * ((e2 : ℝ) * (2 : ℝ)⁻¹ ^ S) :=
            mul_le_mul hP1 h2 (abs_nonneg _) (by positivity)
        _ = ((bsL1 c1 : ℝ) * (e2 : ℝ)) * ((2 : ℝ)⁻¹ ^ S * (2 : ℝ)⁻¹ ^ S) := by ring
    have h2pow : ((2 : ℝ)⁻¹ ^ (2 * S)) = 2 * ((2 : ℝ)⁻¹ ^ (2 * S + 1)) := by
      rw [pow_succ]; ring
    calc |(g1 z - P1) * g2 z + P1 * (g2 z - P2)|
        ≤ |(g1 z - P1) * g2 z| + |P1 * (g2 z - P2)| := abs_add_le _ _
      _ ≤ ((e1 * (bsL1 c2 + e2) : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * S)) +
          ((bsL1 c1 * e2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * S)) := add_le_add ha hb
      _ = ((2 * (e1 * (bsL1 c2 + e2) + bsL1 c1 * e2) : ℕ) : ℝ) *
          ((2 : ℝ)⁻¹ ^ (2 * S + 1)) := by rw [h2pow]; push_cast; ring
  have hP12 : P1 * P2 = ((2 : ℝ)⁻¹ ^ (2 * S + 1)) * evalChebZ (c12.map toIntBS) z := by
    dsimp [P1, P2]; rw [hmul, pow_succ, two_mul, pow_add]; ring
  have h2sh : ((2 : ℝ)⁻¹ ^ (2 * S + 1)) * ((2 ^ sh : ℕ) : ℝ) = (2 : ℝ)⁻¹ ^ 88 := by
    rw [hS, pow_add, Nat.cast_pow, Nat.cast_ofNat]
    have hc : ((2 : ℝ)⁻¹ ^ sh) * ((2 : ℝ) ^ sh) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    calc ((2 : ℝ)⁻¹ ^ 88 * (2 : ℝ)⁻¹ ^ sh) * (2 : ℝ) ^ sh
        = ((2 : ℝ)⁻¹ ^ 88) * (((2 : ℝ)⁻¹ ^ sh) * (2 : ℝ) ^ sh) := by ring
      _ = (2 : ℝ)⁻¹ ^ 88 := by rw [hc, mul_one]
  have htrunc : |P1 * P2 - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cLo.map toIntBS) z| ≤
      (remL1 : ℝ) * ((2 : ℝ)⁻¹ ^ (2 * S + 1)) := by
    rw [hP12, ← h2sh]
    have hpull : ((2 : ℝ)⁻¹ ^ (2 * S + 1)) * evalChebZ (c12.map toIntBS) z -
        (((2 : ℝ)⁻¹ ^ (2 * S + 1)) * ((2 ^ sh : ℕ) : ℝ)) * evalChebZ (cLo.map toIntBS) z =
        ((2 : ℝ)⁻¹ ^ (2 * S + 1)) *
          (evalChebZ (c12.map toIntBS) z - ((2 ^ sh : ℕ) : ℝ) * evalChebZ (cLo.map toIntBS) z) := by
      ring
    rw [hpull, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * S + 1)), mul_comm]
    exact mul_le_mul_of_nonneg_right htake (by positivity)
  have htri : |g1 z * g2 z - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cLo.map toIntBS) z| ≤
      |g1 z * g2 z - P1 * P2| + |P1 * P2 - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cLo.map toIntBS) z| := by
    have : g1 z * g2 z - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cLo.map toIntBS) z =
      (g1 z * g2 z - P1 * P2) + (P1 * P2 - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cLo.map toIntBS) z) := by
      ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  refine htri.trans ((add_le_add hpert htrunc).trans ?_)
  rw [← add_mul, ← Nat.cast_add, hS, pow_add]
  have hrew : (((2 * (e1 * (bsL1 c2 + e2) + bsL1 c1 * e2) + remL1 : ℕ) : ℝ) *
      ((2 : ℝ)⁻¹ ^ 88 * (2 : ℝ)⁻¹ ^ sh)) =
      ((((2 * (e1 * (bsL1 c2 + e2) + bsL1 c1 * e2) + remL1 : ℕ) : ℝ) / ((2 ^ sh : ℕ) : ℝ)) *
        ((2 : ℝ)⁻¹ ^ 88)) := by
    have h2ne : ((2 : ℝ) ^ sh) ≠ 0 := pow_ne_zero sh (by norm_num)
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow]
    field_simp [h2ne]
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [hrew]
  exact mul_le_mul_of_nonneg_right (le_ceilDivNat (pow_pos (by norm_num) sh)) (by positivity)

theorem InBSTubeZ.mul88 (nKeep : ℕ) {t1 t2 : List BSInt × Nat} {g1 g2 : ℝ → ℝ}
    (h1 : InBSTubeZ 88 t1 g1) (h2 : InBSTubeZ 88 t2 g2) :
    InBSTubeZ 88 (bsTubeMul88 nKeep t1 t2) (fun z => g1 z * g2 z) := by
  have hsup2 : ∀ z, -1 ≤ z → z ≤ 1 → |g2 z| ≤ ((bsL1 t2.1 + t2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
    fun z hz1 hz2 => h2.sup_le hz1 hz2
  rcases t1 with ⟨c1, e1⟩; rcases t2 with ⟨c2, e2⟩
  unfold bsTubeMul88 bsTakeDivTailL1
  rcases htake_eq : bsTakeDivTailL1Gen bsP2_89 nKeep (bsChebMul c1 c2) [] 0 with ⟨cLo, remL1⟩
  refine ⟨h1.1.mul h2.1, fun z hz1 hz2 => ?_⟩
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.add_eq, Nat.mul_eq]
  rw [htake_eq]; dsimp only
  rw [bsCeilDiv_eq, bsP2_89_eq]
  have htake := abs_evalChebZ_bsTakeDivTailL1Gen (by rw [bsP2_89_eq]; positivity : 0 < bsP2_89)
    nKeep (bsChebMul c1 c2) hz1 hz2
  try dsimp only at htake
  rw [htake_eq, bsP2_89_eq] at htake
  exact mul_shift_tube_bound hz1 hz2 (h1.2 z hz1 hz2) (h2.2 z hz1 hz2) (hsup2 z hz1 hz2)
    (evalChebZ_bsChebMul c1 c2 z) htake rfl

theorem InBSTubeZ.mul88Scalar (nKeep : ℕ) {t1 t2 : List BSInt × Nat} {g1 g2 : ℝ → ℝ}
    (h1 : InBSTubeZ 88 t1 g1) (h2 : InBSTubeZ 88 t2 g2) :
    InBSTubeZ 88 (bsTubeMul88Scalar nKeep t1 t2) (fun z => g1 z * g2 z) := by
  have hsup2 : ∀ z, -1 ≤ z → z ≤ 1 → |g2 z| ≤ ((bsL1 t2.1 + t2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
    fun z hz1 hz2 => h2.sup_le hz1 hz2
  rcases t1 with ⟨c1, e1⟩; rcases t2 with ⟨c2, e2⟩
  have hmul : ∀ z : ℝ,
      let c12 := match c1 with
        | [] => []
        | [a] => match bsIsZero a with
                 | true => []
                 | false => bsTrimZeros (bsVecScale (bsMul (.pos 2) a) c2)
        | _ => bsChebMul c1 c2
      evalChebZ (c12.map toIntBS) z =
        2 * (evalChebZ (c1.map toIntBS) z * evalChebZ (c2.map toIntBS) z) := by
    intro z
    rcases c1 with _ | ⟨a, _ | ⟨a1, rest⟩⟩
    · simp [evalChebZ]
    · dsimp only
      by_cases ha : bsIsZero a = true
      · rw [ha]
        have haz : toIntBS a = 0 := (bsIsZero_eq_true_iff a).mp ha
        simp [evalChebZ, evalChebAux, haz]
      · have haf : bsIsZero a = false := Bool.eq_false_iff.mpr ha
        rw [haf, evalChebZ_bsTrimZeros, bsVecScale_map, evalChebZ_chebScaleZ]
        simp [evalChebZ, evalChebAux, chebT]; ring
    · exact evalChebZ_bsChebMul (a :: a1 :: rest) c2 z
  unfold bsTubeMul88Scalar bsTakeDivTailL1
  try dsimp only
  set c12 := match c1 with
    | [] => []
    | [a] => match bsIsZero a with
             | true => []
             | false => bsTrimZeros (bsVecScale (bsMul (.pos 2) a) c2)
    | _ => bsChebMul c1 c2
  rcases htake_eq : bsTakeDivTailL1Gen bsP2_89 nKeep c12 [] 0 with ⟨cLo, remL1⟩
  refine ⟨h1.1.mul h2.1, fun z hz1 hz2 => ?_⟩
  try dsimp only
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.add_eq, Nat.mul_eq]
  rw [bsCeilDiv_eq, bsP2_89_eq]
  have htake := abs_evalChebZ_bsTakeDivTailL1Gen (by rw [bsP2_89_eq]; positivity : 0 < bsP2_89)
    nKeep c12 hz1 hz2
  try dsimp only at htake
  rw [htake_eq, bsP2_89_eq] at htake
  exact mul_shift_tube_bound hz1 hz2 (h1.2 z hz1 hz2) (h2.2 z hz1 hz2) (hsup2 z hz1 hz2)
    (hmul z) htake rfl

/-- Prepacked 1D tube invariant for base `B` (`bsP2_208` for `S = 88`, `bsP2_112` for `S = 44`). -/
def ValidPrepacked1D (B : ℕ) (needRev : Bool) (t : List BSInt × Nat) (p : BSPacked1D) : Prop :=
  p.raw = t.1 ∧ p.eps = t.2 ∧ p.len = t.1.length ∧ p.l1 = bsL1 t.1 ∧
  (¬(p.len ≤ 4 ∨ p.l1 = 0) →
    ∃ sP sN : ℕ, sP + sN = p.l1 ∧
      PackedVecSum B (p.raw.map toIntBS) p.paP p.paN sP sN ∧
      (needRev = true → PackedVecSum B (p.raw.map toIntBS).reverse p.prP p.prN sP sN))

lemma validPrepacked1D_bsPrepackTube1DFast_gen (B : ℕ) (needRev : Bool) (t : List BSInt × Nat) :
    ValidPrepacked1D B needRev t
      (match t with
       | (cs, eps) =>
           let M := cs.length
           match bsSplitPosNegRev cs with
           | (revP, revN, sP, sN) =>
               fOptBind (bsForceNatOpt eps) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun epsF =>
               fOptBind (bsForceNatOpt M) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun mF =>
               fOptBind (bsForceNatOpt (Nat.add sP sN)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun l1F =>
               match Nat.ble mF 4 || Nat.beq l1F 0 with
               | true => BSPacked1D.mk cs epsF mF l1F 0 0 0 0
               | false =>
                   fOptBind (bsForceNatOpt (bsPack1DPure B revP 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun paP =>
                   fOptBind (bsForceNatOpt (bsPack1DPure B revN 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun paN =>
                   match needRev with
                   | false => BSPacked1D.mk cs epsF mF l1F paP paN 0 0
                   | true =>
                       fOptBind (bsForceNatOpt (bsPack1DPure B (bsRevPlain revP []) 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun prP =>
                       fOptBind (bsForceNatOpt (bsPack1DPure B (bsRevPlain revN []) 0)) (BSPacked1D.mk [] 0 0 0 0 0 0 0) fun prN =>
                         BSPacked1D.mk cs epsF mF l1F paP paN prP prN) := by
  rcases t with ⟨cs, eps⟩
  try dsimp only
  rcases hsp : bsSplitPosNegRev cs with ⟨revP, revN, sP, sN⟩
  have hpack := bsSplitPosNegRev_packed B cs
  rw [hsp] at hpack
  try dsimp only at hpack ⊢
  simp only [bsForceNatOpt_eq, fOptBind_some, Nat.add_eq]
  by_cases hcond : (Nat.ble cs.length 4 || Nat.beq (sP + sN) 0) = true
  · rw [hcond]
    refine ⟨rfl, rfl, rfl, hpack.1, fun hnot => absurd ?_ hnot⟩
    rcases Bool.or_eq_true_iff.mp hcond with h1 | h2
    · exact Or.inl (Nat.ble_eq.mp h1)
    · exact Or.inr (Nat.beq_eq.mp h2)
  · have hcf : (Nat.ble cs.length 4 || Nat.beq (sP + sN) 0) = false := Bool.eq_false_iff.mpr hcond
    rw [hcf]
    cases needRev with
    | false =>
        exact ⟨rfl, rfl, rfl, hpack.1, fun _ => ⟨sP, sN, rfl, hpack.2.1, fun h => by cases h⟩⟩
    | true =>
        exact ⟨rfl, rfl, rfl, hpack.1, fun _ => ⟨sP, sN, rfl, hpack.2.1, fun _ => hpack.2.2⟩⟩

lemma validPrepacked1D_bsPrepackTube1DFast (needRev : Bool) (t : List BSInt × Nat) :
    ValidPrepacked1D bsP2_208 needRev t (bsPrepackTube1DFast needRev t) :=
  validPrepacked1D_bsPrepackTube1DFast_gen bsP2_208 needRev t

lemma validPrepacked1D_bsPrepack44 (needRev : Bool) (t : List BSInt × Nat) :
    ValidPrepacked1D bsP2_112 needRev t (bsPrepack44 needRev t) :=
  validPrepacked1D_bsPrepackTube1DFast_gen bsP2_112 needRev t

lemma evalChebZ_prepacked_core {B P64 : ℕ} (hP64 : bsP2_64 ≤ P64)
    {s : BSSplit208} (hs : ValidSplit B s)
    {b1 : Bool} {t1 t2 : List BSInt × Nat} {p1 p2 : BSPacked1D}
    (hp1 : ValidPrepacked1D B b1 t1 p1) (hp2 : ValidPrepacked1D B true t2 p2)
    (hlen1 : ¬ p1.len ≤ 4) (hlen2 : ¬ p2.len ≤ 4) (z : ℝ) :
    let c12 :=
      match Nat.beq p1.l1 0 || Nat.beq p2.l1 0 with
      | true => []
      | false =>
          let L := Nat.sub (Nat.add p1.len p2.len) 1
          let s12 := Nat.mul p1.l1 p2.l1
          match Nat.blt s12 B with
          | true =>
              let canSalt := Nat.blt (Nat.add s12 P64) B
              let seed1 := bsMixSeed p1.l1 p2.l1
              let seed2 := Nat.add seed1 1
              let abP := Nat.add (Nat.mul p1.paP p2.paP) (Nat.mul p1.paN p2.paN)
              let abN := Nat.add (Nat.mul p1.paP p2.paN) (Nat.mul p1.paN p2.paP)
              let arP := Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN)
              let arN := Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP)
              let cCauchy := bsUnpackPowSalted s canSalt seed1 L abP abN
              let cCross  := bsUnpackPowSalted s canSalt seed2 L arP arN
              let nSub1 := Nat.sub p2.len 1
              let cCrossPos := bsListDrop nSub1 cCross
              let cCrossNeg := BSInt.pos 0 :: bsRevPlain (bsListTake nSub1 cCross) []
              bsTrimZeros (bsVecAdd cCauchy (bsVecAdd cCrossPos cCrossNeg))
          | false => bsChebMulAux p2.raw 0 p1.raw []
    evalChebZ (c12.map toIntBS) z =
      2 * (evalChebZ (t1.1.map toIntBS) z * evalChebZ (t2.1.map toIntBS) z) := by
  rcases hp1 with ⟨hraw1, _, hlen1_eq, hl1_1, hpack1⟩
  rcases hp2 with ⟨hraw2, _, hlen2_eq, hl1_2, hpack2⟩
  try dsimp only
  by_cases hs0 : (Nat.beq p1.l1 0 || Nat.beq p2.l1 0) = true
  · rw [hs0]
    have hev0 : ∀ xs : List ℤ, chebL1Nat xs = 0 → evalChebZ xs z = 0 := by
      intro xs; unfold evalChebZ
      have : ∀ ys k, chebL1Nat ys = 0 → evalChebAux k ys z = 0 := by
        intro ys; induction ys with
        | nil => intros; rfl
        | cons y yt ih =>
            intro k hy; dsimp [chebL1Nat] at hy
            have hy0 : y = 0 := Int.natAbs_eq_zero.mp (by omega)
            simp [evalChebAux, hy0, ih (k + 1) (by omega)]
      exact this xs 0
    rcases Bool.or_eq_true_iff.mp hs0 with h1 | h2
    · have hz1 : chebL1Nat (t1.1.map toIntBS) = 0 := by
        rw [← bsL1_eq, ← hl1_1]; exact Nat.beq_eq.mp h1
      rw [hev0 _ hz1]; simp [evalChebZ]
    · have hz2 : chebL1Nat (t2.1.map toIntBS) = 0 := by
        rw [← bsL1_eq, ← hl1_2]; exact Nat.beq_eq.mp h2
      rw [hev0 _ hz2]; simp [evalChebZ]
  · have hs0f : (Nat.beq p1.l1 0 || Nat.beq p2.l1 0) = false := Bool.eq_false_iff.mpr hs0
    rw [hs0f]
    dsimp only
    have hl1_ne1 : p1.l1 ≠ 0 := fun h => hs0 (by simp [h])
    have hl1_ne2 : p2.l1 ≠ 0 := fun h => hs0 (by simp [h])
    rcases hpack1 (by tauto) with ⟨sAP, sAN, hsA, hPA, _⟩
    rcases hpack2 (by tauto) with ⟨sBP, sBN, hsB, hPB, hPR_fn⟩
    have hPR := hPR_fn rfl
    set s12 := Nat.mul p1.l1 p2.l1
    by_cases hlt : Nat.blt s12 B = true
    · rw [hlt]; dsimp only
      have hs12_lt : s12 < B := Nat.ble_eq.mp hlt
      have hCauchy := (hPA.cauchyMul hPB).toPackedVec
      have hCross  := (hPA.cauchyMul hPR).toPackedVec
      have hle1 : sAP * sBP + sAN * sBN ≤ s12 := by
        change sAP * sBP + sAN * sBN ≤ p1.l1 * p2.l1; rw [← hsA, ← hsB]; nlinarith
      have hle2 : sAP * sBN + sAN * sBP ≤ s12 := by
        change sAP * sBN + sAN * sBP ≤ p1.l1 * p2.l1; rw [← hsA, ← hsB]; nlinarith
      set seed1 := bsMixSeed p1.l1 p2.l1
      have hseed1 : seed1 ≤ 1073741789 := bsMixSeed_le _ _
      generalize hcs_eq : Nat.blt (Nat.add s12 P64) B = canSalt
      have hcan : canSalt = true → s12 + P64 < B := by
        intro hc
        have hc' : Nat.ble (Nat.succ (Nat.add s12 P64)) B = true := hcs_eq.trans hc
        exact Nat.ble_eq.mp hc'
      set L := p1.len + p2.len - 1
      have hu1 := hCauchy.unpackPowSalted hs
        (Nat.lt_of_le_of_lt hle1 hs12_lt) (Nat.lt_of_le_of_lt hle2 hs12_lt)
        canSalt seed1 L (fun hc =>
          ⟨Nat.lt_of_le_of_lt (Nat.add_le_add hle1 hP64) (hcan hc),
           Nat.lt_of_le_of_lt (Nat.add_le_add hle2 hP64) (hcan hc),
           Nat.le_trans hseed1 (Nat.le_succ 1073741789)⟩)
      have hu2 := hCross.unpackPowSalted hs
        (Nat.lt_of_le_of_lt hle1 hs12_lt) (Nat.lt_of_le_of_lt hle2 hs12_lt)
        canSalt (seed1 + 1) L (fun hc =>
          ⟨Nat.lt_of_le_of_lt (Nat.add_le_add hle1 hP64) (hcan hc),
           Nat.lt_of_le_of_lt (Nat.add_le_add hle2 hP64) (hcan hc),
           Nat.succ_le_succ hseed1⟩)
      rw [evalChebZ_bsTrimZeros]
      simp only [bsVecAdd_map, bsListDrop_eq, bsListTake_eq, bsRevPlain_eq,
        List.append_nil, List.map_cons, List.map_reverse, List.map_take,
        List.map_drop, toIntBS_pos, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      dsimp only [L, seed1] at hu1 hu2
      rw [hu1, hu2, hraw1, hraw2]
      rcases h1_shape : t1.1 with _ | ⟨a0, _ | ⟨a1, asRest⟩⟩
      · exfalso; rw [h1_shape] at hlen1_eq; simp at hlen1_eq; omega
      · exfalso; rw [h1_shape] at hlen1_eq; simp at hlen1_eq; omega
      rcases h2_shape : t2.1 with _ | ⟨b0, _ | ⟨b1, bsRest⟩⟩
      · exfalso; rw [h2_shape] at hlen2_eq; simp at hlen2_eq; omega
      · exfalso; rw [h2_shape] at hlen2_eq; simp at hlen2_eq; omega
      set aZ := (a0 :: a1 :: asRest).map toIntBS
      set bZ := (b0 :: b1 :: bsRest).map toIntBS
      have hsc_l : ∀ c (l : List ℤ), (chebScaleZ c l).length = l.length := by
        intro c l; induction l with | nil => rfl | cons _ _ ihl => simp [chebScaleZ, ihl]
      have had_l : ∀ (p q : List ℤ), (chebAddZ p q).length = max p.length q.length := by
        intro p; induction p with
        | nil => intro q; simp [chebAddZ]
        | cons _ _ ihp => intro q; cases q <;> simp [chebAddZ, ihp]
      have hlen_pm : ∀ (u v : List ℤ), u ≠ [] → v ≠ [] →
          (polyMulZ u v).length = u.length + v.length - 1 := by
        intro u; induction u with
        | nil => intro _ hu; exact absurd rfl hu
        | cons x ut ih =>
            intro v _ hv
            have : 1 ≤ v.length := List.length_pos_iff_ne_nil.mpr hv
            cases ut with
            | nil =>
                simp [polyMulZ, had_l, hsc_l]; omega
            | cons x2 ut2 =>
                have hrec := ih v (List.cons_ne_nil x2 ut2) hv
                simp only [polyMulZ, had_l, hsc_l, List.length_cons] at hrec ⊢
                omega
      have hpad_id : ∀ (k : ℕ) (xs : List ℤ), xs.length = k → padTakeZ k xs = xs := by
        intro k; induction k with
        | zero => intro xs h; cases xs <;> simp at h; rfl
        | succ k' ih =>
            intro xs h; cases xs with
            | nil => simp at h
            | cons x xt => dsimp [padTakeZ]; rw [ih xt (by simp at h; omega)]
      have hL_val : L = aZ.length + bZ.length - 1 := by
        dsimp [L, aZ, bZ]; rw [hlen1_eq, hlen2_eq, h1_shape, h2_shape]; simp
      have hL1 : (polyMulZ aZ bZ).length = L := by
        rw [hlen_pm aZ bZ (by simp [aZ]) (by simp [bZ]), hL_val]
      have hL2 : (polyMulZ aZ bZ.reverse).length = L := by
        rw [hlen_pm aZ bZ.reverse (by simp [aZ]) (by simp [bZ]), List.length_reverse, hL_val]
      rw [hpad_id L _ hL1, hpad_id L _ hL2]
      have hfast := evalChebZ_fastChebMulK 0 0 aZ bZ z
      have haZ_cons : aZ = toIntBS a0 :: (a1 :: asRest).map toIntBS := rfl
      have hbZ_cons : bZ = toIntBS b0 :: (b1 :: bsRest).map toIntBS := rfl
      rw [haZ_cons, hbZ_cons] at hfast
      dsimp only [fastChebMulK] at hfast
      simp only [forceSList_eq, optBind_some, map_toIntS_normS, map_toIntS_sVecAdd,
        List.map_drop, List.map_cons, List.map_reverse, List.map_take,
        map_toIntS_fastPolyMulGuarded] at hfast
      have hp2_sub : p2.len - 1 = (toIntBS b0 :: toIntBS b1 :: bsRest.map toIntBS).length - 1 := by
        rw [hlen2_eq, h2_shape]; simp
      rw [hp2_sub]
      exact hfast
    · have hltf : Nat.blt s12 B = false := Bool.eq_false_iff.mpr hlt
      rw [hltf]; dsimp only
      rw [evalChebZ_bsChebMulAux, hraw1, hraw2]
      change 0 + 2 * (evalChebZ (t1.1.map toIntBS) z * evalChebZ (t2.1.map toIntBS) z) = _
      exact zero_add _

run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← Lean.getEnv
  let val := (env.find? ``bsTubeMul88Pre).get!.value!
  let (fn, ty) ←
    Lean.Meta.withLocalDeclD `B (Lean.mkConst ``Nat) fun fB =>
    Lean.Meta.withLocalDeclD `P64 (Lean.mkConst ``Nat) fun fP64 => do
      let valGen := val.replace fun sub =>
        if sub.isConstOf ``bsP2_208 then some fB
        else if sub.isConstOf ``bsP2_64 then some fP64
        else none
      let fn ← Lean.Meta.mkLambdaFVars #[fB, fP64] valGen
      let ty ← Lean.Meta.inferType fn
      pure (fn, ty)
  Lean.addDecl (.defnDecl {
    name := `TruthMines.UnconditionalPrimeGaps.tubeMul88PreGen
    levelParams := []
    type := ty
    value := fn
    hints := .regular 1000000
    safety := .safe
  })

lemma bsTubeMul88Pre_eq_gen :
    @bsTubeMul88Pre = tubeMul88PreGen bsP2_208 bsP2_64 :=
  kernel_rfl_lhs (@bsTubeMul88Pre)

theorem InBSTubeZ.mul88PreGen {B P64 : ℕ} (hP64 : bsP2_64 ≤ P64)
    {s : BSSplit208} (hs208 : ValidSplit bsP2_208 s) (hsB : ValidSplit B s) (nKeep : ℕ)
    {b1 : Bool} {t1 t2 : List BSInt × Nat} {p1 p2 : BSPacked1D} {g1 g2 : ℝ → ℝ}
    (hp1 : ValidPrepacked1D B b1 t1 p1) (hp2 : ValidPrepacked1D B true t2 p2)
    (h1 : InBSTubeZ 88 t1 g1) (h2 : InBSTubeZ 88 t2 g2) :
    InBSTubeZ 88 (tubeMul88PreGen B P64 s nKeep p1 p2) (fun z => g1 z * g2 z) := by
  have hsup2 : ∀ z, -1 ≤ z → z ≤ 1 → |g2 z| ≤ ((bsL1 t2.1 + t2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
    fun z hz1 hz2 => h2.sup_le hz1 hz2
  unfold tubeMul88PreGen bsTakeDivTailL1
  have hmul : ∀ z : ℝ,
      evalChebZ ((match Nat.ble p1.len 4 || Nat.ble p2.len 4 with
        | true => bsChebMulWithSplit s p1.raw p2.raw
        | false =>
            match Nat.beq p1.l1 0 || Nat.beq p2.l1 0 with
            | true => []
            | false =>
                let L := Nat.sub (Nat.add p1.len p2.len) 1
                let s12 := Nat.mul p1.l1 p2.l1
                match Nat.blt s12 B with
                | true =>
                    let canSalt := Nat.blt (Nat.add s12 P64) B
                    let seed1 := bsMixSeed p1.l1 p2.l1
                    let seed2 := Nat.add seed1 1
                    let abP := Nat.add (Nat.mul p1.paP p2.paP) (Nat.mul p1.paN p2.paN)
                    let abN := Nat.add (Nat.mul p1.paP p2.paN) (Nat.mul p1.paN p2.paP)
                    let arP := Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN)
                    let arN := Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP)
                    let cCauchy := bsUnpackPowSalted s canSalt seed1 L abP abN
                    let cCross := bsUnpackPowSalted s canSalt seed2 L arP arN
                    bsTrimZeros (bsVecAdd cCauchy
                      (bsVecAdd (bsListDrop (Nat.sub p2.len 1) cCross)
                        (.pos 0 :: bsRevPlain (bsListTake (Nat.sub p2.len 1) cCross) [])))
                | false => bsChebMulAux p2.raw 0 p1.raw []).map toIntBS) z =
        2 * (evalChebZ (t1.1.map toIntBS) z * evalChebZ (t2.1.map toIntBS) z) := by
    intro z
    by_cases hmn : (Nat.ble p1.len 4 || Nat.ble p2.len 4) = true
    · rw [hmn, evalChebZ_bsChebMulWithSplit hs208, hp1.1, hp2.1]
    · have hmnf : (Nat.ble p1.len 4 || Nat.ble p2.len 4) = false := Bool.eq_false_iff.mpr hmn
      rw [hmnf]
      have hl1 : ¬ p1.len ≤ 4 := fun h => hmn (by simp [Nat.ble_eq.mpr h])
      have hl2 : ¬ p2.len ≤ 4 := fun h => hmn (by simp [Nat.ble_eq.mpr h])
      exact evalChebZ_prepacked_core hP64 hsB hp1 hp2 hl1 hl2 z
  try dsimp only
  set c12 := match Nat.ble p1.len 4 || Nat.ble p2.len 4 with
    | true => bsChebMulWithSplit s p1.raw p2.raw
    | false =>
        match Nat.beq p1.l1 0 || Nat.beq p2.l1 0 with
        | true => []
        | false =>
            match Nat.blt (Nat.mul p1.l1 p2.l1) B with
            | true =>
                bsTrimZeros (bsVecAdd
                  (bsUnpackPowSalted s (Nat.blt (Nat.add (Nat.mul p1.l1 p2.l1) P64) B)
                    (bsMixSeed p1.l1 p2.l1) (Nat.sub (Nat.add p1.len p2.len) 1)
                    (Nat.add (Nat.mul p1.paP p2.paP) (Nat.mul p1.paN p2.paN))
                    (Nat.add (Nat.mul p1.paP p2.paN) (Nat.mul p1.paN p2.paP)))
                  (bsVecAdd
                    (bsListDrop (Nat.sub p2.len 1)
                      (bsUnpackPowSalted s (Nat.blt (Nat.add (Nat.mul p1.l1 p2.l1) P64) B)
                        (Nat.add (bsMixSeed p1.l1 p2.l1) 1) (Nat.sub (Nat.add p1.len p2.len) 1)
                        (Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN))
                        (Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP))))
                    (.pos 0 :: bsRevPlain (bsListTake (Nat.sub p2.len 1)
                      (bsUnpackPowSalted s (Nat.blt (Nat.add (Nat.mul p1.l1 p2.l1) P64) B)
                        (Nat.add (bsMixSeed p1.l1 p2.l1) 1) (Nat.sub (Nat.add p1.len p2.len) 1)
                        (Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN))
                        (Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP)))) [])))
            | false => bsChebMulAux p2.raw 0 p1.raw []
  rcases htake_eq : bsTakeDivTailL1Gen bsP2_89 nKeep c12 [] 0 with ⟨cLo, remL1⟩
  refine ⟨h1.1.mul h2.1, fun z hz1 hz2 => ?_⟩
  try dsimp only
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.add_eq, Nat.mul_eq]
  rw [bsCeilDiv_eq, bsP2_89_eq, hp1.2.1, hp2.2.1, hp1.2.2.2.1, hp2.2.2.2.1]
  have htake := abs_evalChebZ_bsTakeDivTailL1Gen (by rw [bsP2_89_eq]; positivity : 0 < bsP2_89)
    nKeep c12 hz1 hz2
  try dsimp only at htake
  rw [htake_eq, bsP2_89_eq] at htake
  exact mul_shift_tube_bound hz1 hz2 (h1.2 z hz1 hz2) (h2.2 z hz1 hz2) (hsup2 z hz1 hz2)
    (hmul z) htake rfl

attribute [irreducible] tubeMul88PreGen

theorem InBSTubeZ.mul88Pre {s : BSSplit208} (hs : ValidSplit bsP2_208 s) (nKeep : ℕ)
    {b1 : Bool} {t1 t2 : List BSInt × Nat} {p1 p2 : BSPacked1D} {g1 g2 : ℝ → ℝ}
    (hp1 : ValidPrepacked1D bsP2_208 b1 t1 p1) (hp2 : ValidPrepacked1D bsP2_208 true t2 p2)
    (h1 : InBSTubeZ 88 t1 g1) (h2 : InBSTubeZ 88 t2 g2) :
    InBSTubeZ 88 (bsTubeMul88Pre s nKeep p1 p2) (fun z => g1 z * g2 z) := by
  have heq : bsTubeMul88Pre s nKeep p1 p2 = tubeMul88PreGen bsP2_208 bsP2_64 s nKeep p1 p2 :=
    congrFun (congrFun (congrFun (congrFun bsTubeMul88Pre_eq_gen s) nKeep) p1) p2
  rw [heq]
  exact h1.mul88PreGen le_rfl hs hs nKeep hp1 hp2 h2

run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← Lean.getEnv
  let val := (env.find? ``bsTubeMul44To88Pre).get!.value!
  let (fn, ty) ←
    Lean.Meta.withLocalDeclD `B (Lean.mkConst ``Nat) fun fB =>
    Lean.Meta.withLocalDeclD `P64 (Lean.mkConst ``Nat) fun fP64 => do
      let valGen := val.replace fun sub =>
        if sub.isConstOf ``bsP2_112 then some fB
        else if sub.isConstOf ``bsP2_64 then some fP64
        else none
      let fn ← Lean.Meta.mkLambdaFVars #[fB, fP64] valGen
      let ty ← Lean.Meta.inferType fn
      pure (fn, ty)
  Lean.addDecl (.defnDecl {
    name := `TruthMines.UnconditionalPrimeGaps.tubeMul44To88PreGen
    levelParams := []
    type := ty
    value := fn
    hints := .regular 1000000
    safety := .safe
  })

lemma bsTubeMul44To88Pre_eq_gen :
    @bsTubeMul44To88Pre = tubeMul44To88PreGen bsP2_112 bsP2_64 :=
  kernel_rfl_lhs (@bsTubeMul44To88Pre)

theorem InBSTubeZ.mul44To88PreGen {B P64 : ℕ} (hP64 : bsP2_64 ≤ P64)
    {s112 : BSSplit208} (hs : ValidSplit B s112) (nKeep : ℕ)
    {b1 : Bool} {t1 t2 : List BSInt × Nat} {p1 p2 : BSPacked1D} {g1 g2 : ℝ → ℝ}
    (hp1 : ValidPrepacked1D B b1 t1 p1) (hp2 : ValidPrepacked1D B true t2 p2)
    (h1 : InBSTubeZ 44 t1 g1) (h2 : InBSTubeZ 44 t2 g2) :
    InBSTubeZ 88 (tubeMul44To88PreGen B P64 s112 nKeep p1 p2) (fun z => g1 z * g2 z) := by
  have hsup2 : ∀ z, -1 ≤ z → z ≤ 1 → |g2 z| ≤ ((bsL1 t2.1 + t2.2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 44) :=
    fun z hz1 hz2 => h2.sup_le hz1 hz2
  unfold tubeMul44To88PreGen
  have hmul : ∀ z : ℝ,
      evalChebZ ((match Nat.ble p1.len 4 || Nat.ble p2.len 4 with
        | true => bsChebMul p1.raw p2.raw
        | false =>
            match Nat.beq p1.l1 0 || Nat.beq p2.l1 0 with
            | true => []
            | false =>
                let L := Nat.sub (Nat.add p1.len p2.len) 1
                let s12 := Nat.mul p1.l1 p2.l1
                match Nat.blt s12 B with
                | true =>
                    let canSalt := Nat.blt (Nat.add s12 P64) B
                    let seed1 := bsMixSeed p1.l1 p2.l1
                    let seed2 := Nat.add seed1 1
                    let abP := Nat.add (Nat.mul p1.paP p2.paP) (Nat.mul p1.paN p2.paN)
                    let abN := Nat.add (Nat.mul p1.paP p2.paN) (Nat.mul p1.paN p2.paP)
                    let arP := Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN)
                    let arN := Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP)
                    let cCauchy := bsUnpackPowSalted s112 canSalt seed1 L abP abN
                    let cCross := bsUnpackPowSalted s112 canSalt seed2 L arP arN
                    bsTrimZeros (bsVecAdd cCauchy
                      (bsVecAdd (bsListDrop (Nat.sub p2.len 1) cCross)
                        (.pos 0 :: bsRevPlain (bsListTake (Nat.sub p2.len 1) cCross) [])))
                | false => bsChebMulAux p2.raw 0 p1.raw []).map toIntBS) z =
        2 * (evalChebZ (t1.1.map toIntBS) z * evalChebZ (t2.1.map toIntBS) z) := by
    intro z
    by_cases hmn : (Nat.ble p1.len 4 || Nat.ble p2.len 4) = true
    · rw [hmn, evalChebZ_bsChebMul, hp1.1, hp2.1]
    · have hmnf : (Nat.ble p1.len 4 || Nat.ble p2.len 4) = false := Bool.eq_false_iff.mpr hmn
      rw [hmnf]
      have hl1 : ¬ p1.len ≤ 4 := fun h => hmn (by simp [Nat.ble_eq.mpr h])
      have hl2 : ¬ p2.len ≤ 4 := fun h => hmn (by simp [Nat.ble_eq.mpr h])
      exact evalChebZ_prepacked_core hP64 hs hp1 hp2 hl1 hl2 z
  try dsimp only
  set c12 := match Nat.ble p1.len 4 || Nat.ble p2.len 4 with
    | true => bsChebMul p1.raw p2.raw
    | false =>
        match Nat.beq p1.l1 0 || Nat.beq p2.l1 0 with
        | true => []
        | false =>
            match Nat.blt (Nat.mul p1.l1 p2.l1) B with
            | true =>
                bsTrimZeros (bsVecAdd
                  (bsUnpackPowSalted s112 (Nat.blt (Nat.add (Nat.mul p1.l1 p2.l1) P64) B)
                    (bsMixSeed p1.l1 p2.l1) (Nat.sub (Nat.add p1.len p2.len) 1)
                    (Nat.add (Nat.mul p1.paP p2.paP) (Nat.mul p1.paN p2.paN))
                    (Nat.add (Nat.mul p1.paP p2.paN) (Nat.mul p1.paN p2.paP)))
                  (bsVecAdd
                    (bsListDrop (Nat.sub p2.len 1)
                      (bsUnpackPowSalted s112 (Nat.blt (Nat.add (Nat.mul p1.l1 p2.l1) P64) B)
                        (Nat.add (bsMixSeed p1.l1 p2.l1) 1) (Nat.sub (Nat.add p1.len p2.len) 1)
                        (Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN))
                        (Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP))))
                    (.pos 0 :: bsRevPlain (bsListTake (Nat.sub p2.len 1)
                      (bsUnpackPowSalted s112 (Nat.blt (Nat.add (Nat.mul p1.l1 p2.l1) P64) B)
                        (Nat.add (bsMixSeed p1.l1 p2.l1) 1) (Nat.sub (Nat.add p1.len p2.len) 1)
                        (Nat.add (Nat.mul p1.paP p2.prP) (Nat.mul p1.paN p2.prN))
                        (Nat.add (Nat.mul p1.paP p2.prN) (Nat.mul p1.paN p2.prP)))) [])))
            | false => bsChebMulAux p2.raw 0 p1.raw []
  rcases htake_eq : bsTakeDivTailL1Gen 2 nKeep c12 [] 0 with ⟨cLo, remL1⟩
  refine ⟨h1.1.mul h2.1, fun z hz1 hz2 => ?_⟩
  try dsimp only
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.add_eq, Nat.mul_eq]
  rw [bsCeilDiv_eq, hp1.2.1, hp2.2.1, hp1.2.2.2.1, hp2.2.2.2.1]
  have htake := abs_evalChebZ_bsTakeDivTailL1Gen (by norm_num : 0 < 2) nKeep c12 hz1 hz2
  try dsimp only at htake
  rw [htake_eq] at htake
  have htake' : |evalChebZ (c12.map toIntBS) z - ((2 ^ 1 : ℕ) : ℝ) * evalChebZ (cLo.map toIntBS) z| ≤ (remL1 : ℝ) := by
    simpa using htake
  simpa using mul_shift_tube_bound (sh := 1) hz1 hz2 (h1.2 z hz1 hz2) (h2.2 z hz1 hz2)
    (hsup2 z hz1 hz2) (hmul z) htake' rfl

attribute [irreducible] tubeMul44To88PreGen

theorem InBSTubeZ.mul44To88Pre {s112 : BSSplit208} (hs : ValidSplit bsP2_112 s112) (nKeep : ℕ)
    {b1 : Bool} {t1 t2 : List BSInt × Nat} {p1 p2 : BSPacked1D} {g1 g2 : ℝ → ℝ}
    (hp1 : ValidPrepacked1D bsP2_112 b1 t1 p1) (hp2 : ValidPrepacked1D bsP2_112 true t2 p2)
    (h1 : InBSTubeZ 44 t1 g1) (h2 : InBSTubeZ 44 t2 g2) :
    InBSTubeZ 88 (bsTubeMul44To88Pre s112 nKeep p1 p2) (fun z => g1 z * g2 z) := by
  have heq : bsTubeMul44To88Pre s112 nKeep p1 p2 = tubeMul44To88PreGen bsP2_112 bsP2_64 s112 nKeep p1 p2 :=
    congrFun (congrFun (congrFun (congrFun bsTubeMul44To88Pre_eq_gen s112) nKeep) p1) p2
  rw [heq]
  exact h1.mul44To88PreGen le_rfl hs nKeep hp1 hp2 h2

/-! ### `BSScalarVec1D`, `bsTubeAddMul88ScalarPre`, `bsPolyIntTube`, `bsPolyIntEndTube` & `bsMkLinT` -/

def ValidScalarVec1D (pv : BSScalarVec1D) (g : ℝ → ℝ) : Prop :=
  pv.l1 = bsL1 pv.cTrim ∧ InBSTubeZ 88 (pv.cTrim, pv.eps) g

def addScale89LoopGen (P89 : ℕ) (twoA : BSInt) (cs0 : List BSInt) (k0 : Nat)
    (cAcc0 accOut0 : List BSInt) (remAcc0 : Nat) : List BSInt × Nat :=
  @List.rec BSInt (fun _ => Nat → List BSInt → List BSInt → Nat → List BSInt × Nat)
    (fun _ cAcc accOut remAcc => (bsRevPlain accOut cAcc, remAcc))
    (fun b cs ih k cAcc accOut remAcc =>
      match Nat.beq k 0 with
      | true => (bsRevPlain accOut cAcc, Nat.add remAcc (Nat.mul (bsMag twoA) (bsL1 (b :: cs))))
      | false =>
          let k' := Nat.sub k 1
          match bsMul twoA b with
          | .pos m =>
              let q := Nat.div m P89
              let rem' := Nat.add remAcc (Nat.mod m P89)
              match cAcc with
              | [] => ih k' [] (bsMkPos q :: accOut) rem'
              | a :: cAcc' => ih k' cAcc' (bsNorm (bsAdd a (.pos q)) :: accOut) rem'
          | .neg m =>
              match Nat.beq m 0 with
              | true =>
                  match cAcc with
                  | [] => ih k' [] (.pos 0 :: accOut) remAcc
                  | a :: cAcc' => ih k' cAcc' (a :: accOut) remAcc
              | false =>
                  let q := Nat.div (Nat.sub (Nat.add m P89) 1) P89
                  let rem' := Nat.add remAcc (Nat.sub (Nat.mul q P89) m)
                  match cAcc with
                  | [] => ih k' [] (bsMkNeg q :: accOut) rem'
                  | a :: cAcc' => ih k' cAcc' (bsNorm (bsAdd a (.neg q)) :: accOut) rem')
    cs0 k0 cAcc0 accOut0 remAcc0

run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← Lean.getEnv
  let val1 := (env.find? ``bsAddScaleTakeDivTail89).get!.value!
  let (fn1, ty1) ←
    Lean.Meta.withLocalDeclD `P89 (Lean.mkConst ``Nat) fun fP89 => do
      let valGen := val1.replace fun sub =>
        if sub.isConstOf ``bsP2_89 then some fP89 else none
      let fn ← Lean.Meta.mkLambdaFVars #[fP89] valGen
      let ty ← Lean.Meta.inferType fn
      pure (fn, ty)
  Lean.addDecl (.defnDecl {
    name := `TruthMines.UnconditionalPrimeGaps.addScaleTakeDivTail89Gen
    levelParams := []
    type := ty1
    value := fn1
    hints := .regular 1000000
    safety := .safe
  })
  let val2 := (env.find? ``bsTubeAddMul88ScalarPre).get!.value!
  let (fn2, ty2) ←
    Lean.Meta.withLocalDeclD `P89 (Lean.mkConst ``Nat) fun fP89 => do
      let valGen := val2.replace fun sub =>
        if sub.isConstOf ``bsAddScaleTakeDivTail89 then
          some (Lean.mkApp (Lean.mkConst `TruthMines.UnconditionalPrimeGaps.addScaleTakeDivTail89Gen) fP89)
        else if sub.isConstOf ``bsP2_89 then some fP89
        else none
      let fn ← Lean.Meta.mkLambdaFVars #[fP89] valGen
      let ty ← Lean.Meta.inferType fn
      pure (fn, ty)
  Lean.addDecl (.defnDecl {
    name := `TruthMines.UnconditionalPrimeGaps.tubeAddMul88ScalarPreGen
    levelParams := []
    type := ty2
    value := fn2
    hints := .regular 1000000
    safety := .safe
  })

lemma addScaleTakeDivTail89Gen_eq_loop (P89 : ℕ) (twoA : BSInt) (k0 : ℕ) (cs0 cAcc0 : List BSInt) :
    addScaleTakeDivTail89Gen P89 twoA k0 cs0 cAcc0 =
      addScale89LoopGen P89 twoA cs0 k0 cAcc0 [] 0 := rfl

lemma bsTubeAddMul88ScalarPre_eq_gen :
    @bsTubeAddMul88ScalarPre = tubeAddMul88ScalarPreGen bsP2_89 :=
  kernel_rfl_lhs (@bsTubeAddMul88ScalarPre)

lemma addScale89LoopGen_spec {P89 : ℕ} (hsh : 0 < P89) (twoA : BSInt)
    {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z ≤ 1) :
    ∀ (cs : List BSInt) (k : ℕ) (cAcc accOut : List BSInt) (remAcc : ℕ),
      let res := addScale89LoopGen P89 twoA cs k cAcc accOut remAcc
      |((P89 : ℝ) * (evalChebZ (accOut.reverse.map toIntBS) z +
            evalChebAux accOut.length (cAcc.map toIntBS) z) +
          (toIntBS twoA : ℝ) * evalChebAux accOut.length (cs.map toIntBS) z) -
        (P89 : ℝ) * evalChebZ (res.1.map toIntBS) z| ≤
        (res.2 : ℝ) - (remAcc : ℝ)
  | [], _, cAcc, accOut, remAcc => by
      dsimp [addScale89LoopGen]
      rw [bsRevPlain_eq, List.map_append]
      unfold evalChebZ
      rw [evalChebAux_append_pub, List.length_map, List.length_reverse]
      simp
  | b :: cs, 0, cAcc, accOut, remAcc => by
      have hstep0 : addScale89LoopGen P89 twoA (b :: cs) 0 cAcc accOut remAcc =
          (bsRevPlain accOut cAcc, remAcc + bsMag twoA * bsL1 (b :: cs)) := rfl
      dsimp only; rw [hstep0]; dsimp only
      rw [bsRevPlain_eq, List.map_append]
      unfold evalChebZ
      rw [evalChebAux_append_pub, List.length_map, List.length_reverse, Nat.zero_add]
      have hsub : ((P89 : ℝ) * (evalChebAux 0 (accOut.reverse.map toIntBS) z +
            evalChebAux accOut.length (cAcc.map toIntBS) z) +
          (toIntBS twoA : ℝ) * evalChebAux accOut.length ((b :: cs).map toIntBS) z) -
        (P89 : ℝ) * (evalChebAux 0 (accOut.reverse.map toIntBS) z +
          evalChebAux accOut.length (cAcc.map toIntBS) z) =
        (toIntBS twoA : ℝ) * evalChebAux accOut.length ((b :: cs).map toIntBS) z := by ring
      rw [hsub, Nat.cast_add, add_sub_cancel_left, Nat.cast_mul, abs_mul,
        ← Int.cast_abs, Int.abs_eq_natAbs, natAbs_toIntBS, Int.cast_natCast, bsL1_eq]
      exact mul_le_mul_of_nonneg_left
        (abs_evalChebAux_le_l1 hz1 hz2 ((b :: cs).map toIntBS) accOut.length) (Nat.cast_nonneg _)
  | b :: cs, k + 1, cAcc, accOut, remAcc => by
      have hstep_all :
          ∃ (v : BSInt) (cAcc' : List BSInt) (r : ℕ),
            addScale89LoopGen P89 twoA (b :: cs) (k + 1) cAcc accOut remAcc =
              addScale89LoopGen P89 twoA cs k cAcc' (v :: accOut) (remAcc + r) ∧
            |((P89 : ℝ) * evalChebAux accOut.length (cAcc.map toIntBS) z +
                (toIntBS twoA : ℝ) * (toIntBS b : ℝ) * chebT accOut.length z) -
              (P89 : ℝ) * ((toIntBS v : ℝ) * chebT accOut.length z +
                evalChebAux (accOut.length + 1) (cAcc'.map toIntBS) z)| ≤ (r : ℝ) := by
        cases hmul : bsMul twoA b with
        | pos m =>
            set q := m / P89
            set r := m % P89
            have hm_eq : (toIntBS twoA : ℝ) * (toIntBS b : ℝ) = (m : ℝ) := by
              have := congrArg (fun z : ℤ => (z : ℝ)) (toIntBS_bsMul twoA b)
              rw [hmul, toIntBS_pos] at this; push_cast at this; exact this.symm
            have hdiv : (m : ℝ) - (P89 : ℝ) * (q : ℝ) = (r : ℝ) := by
              have := Nat.div_add_mod m P89
              have hR : (P89 : ℝ) * (q : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast this
              linarith
            cases cAcc with
            | nil =>
                refine ⟨bsMkPos q, [], r, ?_, ?_⟩
                · change (match bsMul twoA b with
                    | .pos m => addScale89LoopGen P89 twoA cs k [] (bsMkPos (Nat.div m P89) :: accOut) (Nat.add remAcc (Nat.mod m P89))
                    | .neg m => _) = _
                  rw [hmul]; rfl
                · simp only [List.map_nil, evalChebAux, mul_zero, zero_add, add_zero,
                    toIntBS_bsMkPos, Int.cast_natCast]
                  have heq : (toIntBS twoA : ℝ) * (toIntBS b : ℝ) * chebT accOut.length z -
                      (P89 : ℝ) * ((q : ℝ) * chebT accOut.length z) =
                      (r : ℝ) * chebT accOut.length z := by rw [hm_eq, ← hdiv]; ring
                  rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
                  calc (r : ℝ) * |chebT accOut.length z| ≤ (r : ℝ) * 1 :=
                        mul_le_mul_of_nonneg_left (abs_chebT_le_one hz1 hz2 _) (Nat.cast_nonneg r)
                    _ = (r : ℝ) := mul_one _
            | cons a cAcc' =>
                refine ⟨bsNorm (bsAdd a (.pos q)), cAcc', r, ?_, ?_⟩
                · change (match bsMul twoA b with
                    | .pos m => addScale89LoopGen P89 twoA cs k cAcc' (bsNorm (bsAdd a (.pos (Nat.div m P89))) :: accOut) (Nat.add remAcc (Nat.mod m P89))
                    | .neg m => _) = _
                  rw [hmul]; rfl
                · simp only [List.map_cons, evalChebAux, toIntBS_bsNorm, toIntBS_bsAdd,
                    toIntBS_pos, Int.cast_add, Int.cast_natCast]
                  have heq : ((P89 : ℝ) * ((toIntBS a : ℝ) * chebT accOut.length z +
                        evalChebAux (accOut.length + 1) (cAcc'.map toIntBS) z) +
                      (toIntBS twoA : ℝ) * (toIntBS b : ℝ) * chebT accOut.length z) -
                      (P89 : ℝ) * (((toIntBS a : ℝ) + (q : ℝ)) * chebT accOut.length z +
                        evalChebAux (accOut.length + 1) (cAcc'.map toIntBS) z) =
                      (r : ℝ) * chebT accOut.length z := by rw [hm_eq, ← hdiv]; ring
                  rw [heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
                  calc (r : ℝ) * |chebT accOut.length z| ≤ (r : ℝ) * 1 :=
                        mul_le_mul_of_nonneg_left (abs_chebT_le_one hz1 hz2 _) (Nat.cast_nonneg r)
                    _ = (r : ℝ) := mul_one _
        | neg m =>
            have hm_eq : (toIntBS twoA : ℝ) * (toIntBS b : ℝ) = -(m : ℝ) := by
              have := congrArg (fun z : ℤ => (z : ℝ)) (toIntBS_bsMul twoA b)
              rw [hmul, toIntBS_neg] at this; push_cast at this; exact this.symm
            cases m with
            | zero =>
                cases cAcc with
                | nil =>
                    refine ⟨.pos 0, [], 0, ?_, ?_⟩
                    · change (match bsMul twoA b with
                        | .pos _ => _
                        | .neg m => match Nat.beq m 0 with
                          | true => addScale89LoopGen P89 twoA cs k [] (.pos 0 :: accOut) remAcc
                          | false => _) = _
                      rw [hmul]; rfl
                    · simp [hm_eq]
                | cons a cAcc' =>
                    refine ⟨a, cAcc', 0, ?_, ?_⟩
                    · change (match bsMul twoA b with
                        | .pos _ => _
                        | .neg m => match Nat.beq m 0 with
                          | true => addScale89LoopGen P89 twoA cs k cAcc' (a :: accOut) remAcc
                          | false => _) = _
                      rw [hmul]; rfl
                    · simp [hm_eq]
            | succ m' =>
                set mPos := m' + 1
                set q := (mPos + P89 - 1) / P89
                set r := q * P89 - mPos
                have hqm : mPos ≤ q * P89 := le_ceil_mul_div hsh
                have hdiv : -(mPos : ℝ) + (P89 : ℝ) * (q : ℝ) = (r : ℝ) := by
                  dsimp [r]; rw [Nat.cast_sub hqm, Nat.cast_mul]; ring
                cases cAcc with
                | nil =>
                    refine ⟨bsMkNeg q, [], r, ?_, ?_⟩
                    · change (match bsMul twoA b with
                        | .pos _ => _
                        | .neg m => match Nat.beq m 0 with
                          | true => _
                          | false => addScale89LoopGen P89 twoA cs k []
                              (bsMkNeg (Nat.div (Nat.sub (Nat.add m P89) 1) P89) :: accOut)
                              (Nat.add remAcc (Nat.sub (Nat.mul (Nat.div (Nat.sub (Nat.add m P89) 1) P89) P89) m))) = _
                      rw [hmul]; rfl
                    · simp only [List.map_nil, evalChebAux, mul_zero, zero_add, add_zero,
                        toIntBS_bsMkNeg, Int.cast_neg, Int.cast_natCast]
                      have heq' : (toIntBS twoA : ℝ) * (toIntBS b : ℝ) * chebT accOut.length z -
                          (P89 : ℝ) * (-(q : ℝ) * chebT accOut.length z) =
                          (-(mPos : ℝ) + (P89 : ℝ) * (q : ℝ)) * chebT accOut.length z := by
                        rw [hm_eq]; dsimp [mPos]; ring
                      rw [heq', hdiv, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
                      calc (r : ℝ) * |chebT accOut.length z| ≤ (r : ℝ) * 1 :=
                            mul_le_mul_of_nonneg_left (abs_chebT_le_one hz1 hz2 _) (Nat.cast_nonneg r)
                        _ = (r : ℝ) := mul_one _
                | cons a cAcc' =>
                    refine ⟨bsNorm (bsAdd a (.neg q)), cAcc', r, ?_, ?_⟩
                    · change (match bsMul twoA b with
                        | .pos _ => _
                        | .neg m => match Nat.beq m 0 with
                          | true => _
                          | false => addScale89LoopGen P89 twoA cs k cAcc'
                              (bsNorm (bsAdd a (.neg (Nat.div (Nat.sub (Nat.add m P89) 1) P89))) :: accOut)
                              (Nat.add remAcc (Nat.sub (Nat.mul (Nat.div (Nat.sub (Nat.add m P89) 1) P89) P89) m))) = _
                      rw [hmul]; rfl
                    · simp only [List.map_cons, evalChebAux, toIntBS_bsNorm, toIntBS_bsAdd,
                        toIntBS_neg, Int.cast_add, Int.cast_neg, Int.cast_natCast]
                      have heq' : ((P89 : ℝ) * ((toIntBS a : ℝ) * chebT accOut.length z +
                            evalChebAux (accOut.length + 1) (cAcc'.map toIntBS) z) +
                          (toIntBS twoA : ℝ) * (toIntBS b : ℝ) * chebT accOut.length z) -
                          (P89 : ℝ) * (((toIntBS a : ℝ) + -(q : ℝ)) * chebT accOut.length z +
                            evalChebAux (accOut.length + 1) (cAcc'.map toIntBS) z) =
                          (-(mPos : ℝ) + (P89 : ℝ) * (q : ℝ)) * chebT accOut.length z := by
                        rw [hm_eq]; dsimp [mPos]; ring
                      rw [heq', hdiv, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
                      calc (r : ℝ) * |chebT accOut.length z| ≤ (r : ℝ) * 1 :=
                            mul_le_mul_of_nonneg_left (abs_chebT_le_one hz1 hz2 _) (Nat.cast_nonneg r)
                        _ = (r : ℝ) := mul_one _
      rcases hstep_all with ⟨v, cAcc', r, hstep_eq, hstep_bnd⟩
      dsimp only
      rw [hstep_eq]
      have hih := addScale89LoopGen_spec hsh twoA hz1 hz2 cs k cAcc' (v :: accOut) (remAcc + r)
      dsimp only at hih
      have hrev : evalChebZ ((v :: accOut).reverse.map toIntBS) z =
          evalChebZ (accOut.reverse.map toIntBS) z + (toIntBS v : ℝ) * chebT accOut.length z := by
        rw [List.reverse_cons, List.map_append, evalChebZ, evalChebAux_append_pub]
        simp [evalChebZ, evalChebAux]
      set res := addScale89LoopGen P89 twoA cs k cAcc' (v :: accOut) (remAcc + r)
      have hsplit : ((P89 : ℝ) * (evalChebZ (accOut.reverse.map toIntBS) z +
            evalChebAux accOut.length (cAcc.map toIntBS) z) +
          (toIntBS twoA : ℝ) * evalChebAux accOut.length ((b :: cs).map toIntBS) z) -
          (P89 : ℝ) * evalChebZ (res.1.map toIntBS) z =
          (((P89 : ℝ) * evalChebAux accOut.length (cAcc.map toIntBS) z +
              (toIntBS twoA : ℝ) * (toIntBS b : ℝ) * chebT accOut.length z) -
            (P89 : ℝ) * ((toIntBS v : ℝ) * chebT accOut.length z +
              evalChebAux (accOut.length + 1) (cAcc'.map toIntBS) z)) +
          (((P89 : ℝ) * (evalChebZ ((v :: accOut).reverse.map toIntBS) z +
              evalChebAux (v :: accOut).length (cAcc'.map toIntBS) z) +
            (toIntBS twoA : ℝ) * evalChebAux (v :: accOut).length (cs.map toIntBS) z) -
            (P89 : ℝ) * evalChebZ (res.1.map toIntBS) z) := by
        rw [hrev]; simp only [List.map_cons, List.length_cons, evalChebAux]; ring
      rw [hsplit]
      have htri := (abs_add_le _ _).trans (add_le_add hstep_bnd hih)
      rw [Nat.cast_add] at htri
      linarith

theorem InBSTubeZ.addMul88ScalarPreGen {P89 : ℕ} (hP89 : P89 = 2 ^ 89)
    (nKeep : ℕ) {wAcc tScalar : List BSInt × Nat}
    {pv : BSScalarVec1D} {gAcc gSc gVec : ℝ → ℝ}
    (hAcc : InBSTubeZ 88 wAcc gAcc) (hSc : InBSTubeZ 88 tScalar gSc)
    (hVec : ValidScalarVec1D pv gVec) :
    InBSTubeZ 88 (tubeAddMul88ScalarPreGen P89 nKeep wAcc tScalar pv)
      (fun z => gAcc z + gSc z * gVec z) := by
  have hsh : 0 < P89 := by rw [hP89]; positivity
  rcases hVec with ⟨hpv_l1, hVecT⟩
  rcases wAcc with ⟨cAcc, eAcc⟩
  rcases tScalar with ⟨c1, e1⟩
  rcases c1 with _ | ⟨a, _ | ⟨a1, rest⟩⟩
  · unfold tubeAddMul88ScalarPreGen
    dsimp only
    simp only [bsForceNatOpt_eq, fOptBind_some]
    refine ⟨hAcc.1.add (hSc.1.mul hVecT.1), fun z hz1 hz2 => ?_⟩
    have hsc_abs : |gSc z| ≤ (e1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
      have h := hSc.2 z hz1 hz2
      simpa [evalChebZ, evalChebAux] using h
    have hvec_abs : |gVec z| ≤ ((pv.l1 + pv.eps : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
      rw [hpv_l1]; exact hVecT.sup_le hz1 hz2
    have hprod : |gSc z * gVec z| ≤
        (bsCeilDiv (2 * (e1 * (pv.l1 + pv.eps) + bsL1 [] * pv.eps)) P89 : ℝ) *
          ((2 : ℝ)⁻¹ ^ 88) := by
      rw [abs_mul, bsCeilDiv_eq, hP89]
      calc |gSc z| * |gVec z|
          ≤ ((e1 : ℝ) * (2 : ℝ)⁻¹ ^ 88) * (((pv.l1 + pv.eps : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 88) :=
            mul_le_mul hsc_abs hvec_abs (abs_nonneg _) (by positivity)
        _ = (((2 * (e1 * (pv.l1 + pv.eps) + 0 * pv.eps) : ℕ) : ℝ) / ((2 ^ 89 : ℕ) : ℝ)) *
              ((2 : ℝ)⁻¹ ^ 88) := by
            push_cast; rw [inv_pow]; field_simp; ring
        _ ≤ (ceilDivNat (2 * (e1 * (pv.l1 + pv.eps) + bsL1 [] * pv.eps)) (2 ^ 89) : ℝ) *
              ((2 : ℝ)⁻¹ ^ 88) :=
            mul_le_mul_of_nonneg_right (le_ceilDivNat (by positivity)) (by positivity)
    dsimp only; simp only [Nat.add_eq, Nat.mul_eq]
    have hsplit : (gAcc z + gSc z * gVec z) - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cAcc.map toIntBS) z =
        (gAcc z - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cAcc.map toIntBS) z) + gSc z * gVec z := by ring
    rw [hsplit, Nat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hAcc.2 z hz1 hz2) hprod)
  · unfold tubeAddMul88ScalarPreGen
    by_cases ha0 : bsIsZero a = true
    · dsimp only; rw [ha0]
      simp only [bsForceNatOpt_eq, fOptBind_some]
      have haz : toIntBS a = 0 := (bsIsZero_eq_true_iff a).mp ha0
      refine ⟨hAcc.1.add (hSc.1.mul hVecT.1), fun z hz1 hz2 => ?_⟩
      have hsc_abs : |gSc z| ≤ (e1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
        have h := hSc.2 z hz1 hz2
        simpa [evalChebZ, evalChebAux, haz] using h
      have hvec_abs : |gVec z| ≤ ((pv.l1 + pv.eps : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
        rw [hpv_l1]; exact hVecT.sup_le hz1 hz2
      have h0l1 : bsL1 [a] = 0 := by rw [bsL1_eq]; simp [chebL1Nat, haz]
      have hprod : |gSc z * gVec z| ≤
          (bsCeilDiv (2 * (e1 * (pv.l1 + pv.eps) + bsL1 [a] * pv.eps)) P89 : ℝ) *
            ((2 : ℝ)⁻¹ ^ 88) := by
        rw [abs_mul, bsCeilDiv_eq, hP89, h0l1]
        calc |gSc z| * |gVec z|
            ≤ ((e1 : ℝ) * (2 : ℝ)⁻¹ ^ 88) * (((pv.l1 + pv.eps : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 88) :=
              mul_le_mul hsc_abs hvec_abs (abs_nonneg _) (by positivity)
          _ = (((2 * (e1 * (pv.l1 + pv.eps) + 0 * pv.eps) : ℕ) : ℝ) / ((2 ^ 89 : ℕ) : ℝ)) *
                ((2 : ℝ)⁻¹ ^ 88) := by
              push_cast; rw [inv_pow]; field_simp; ring
          _ ≤ (ceilDivNat (2 * (e1 * (pv.l1 + pv.eps) + 0 * pv.eps)) (2 ^ 89) : ℝ) *
                ((2 : ℝ)⁻¹ ^ 88) :=
              mul_le_mul_of_nonneg_right (le_ceilDivNat (by positivity)) (by positivity)
      dsimp only; simp only [Nat.add_eq, Nat.mul_eq]
      have hsplit : (gAcc z + gSc z * gVec z) - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cAcc.map toIntBS) z =
          (gAcc z - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cAcc.map toIntBS) z) + gSc z * gVec z := by ring
      rw [hsplit, Nat.cast_add, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hAcc.2 z hz1 hz2) hprod)
    · have haf : bsIsZero a = false := Bool.eq_false_iff.mpr ha0
      dsimp only; rw [haf]; dsimp only
      rw [addScaleTakeDivTail89Gen_eq_loop]
      set twoA := bsNorm (bsMul (.pos 2) a)
      rcases hloop_eq : addScale89LoopGen P89 twoA pv.cTrim nKeep cAcc [] 0 with ⟨cOut, remL1⟩
      refine ⟨hAcc.1.add (hSc.1.mul hVecT.1), fun z hz1 hz2 => ?_⟩
      dsimp only
      simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd,
        Nat.add_eq, Nat.mul_eq]
      have hloop := addScale89LoopGen_spec hsh twoA hz1 hz2 pv.cTrim nKeep cAcc [] 0
      simp only [List.reverse_nil, List.map_nil, List.length_nil] at hloop
      rw [hloop_eq] at hloop
      have h0 : evalChebZ [] z = 0 := rfl
      rw [h0, zero_add, Nat.cast_zero, sub_zero] at hloop
      set PAcc := ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cAcc.map toIntBS) z
      set PSc  := ((2 : ℝ)⁻¹ ^ 88) * evalChebZ ([a].map toIntBS) z
      set PVec := ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (pv.cTrim.map toIntBS) z
      have hPSc_abs : |PSc| ≤ (bsL1 [a] : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
        dsimp [PSc]
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 88), mul_comm, bsL1_eq]
        exact mul_le_mul_of_nonneg_right (abs_evalChebZ_le_l1 hz1 hz2) (by positivity)
      have hvec_sup : |gVec z| ≤ ((pv.l1 + pv.eps : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
        rw [hpv_l1]; exact hVecT.sup_le hz1 hz2
      have hpert : |gSc z * gVec z - PSc * PVec| ≤
          ((2 * (e1 * (pv.l1 + pv.eps) + bsL1 [a] * pv.eps) : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 177) := by
        have hs : gSc z * gVec z - PSc * PVec = (gSc z - PSc) * gVec z + PSc * (gVec z - PVec) := by
          ring
        rw [hs]
        have ha1 : |(gSc z - PSc) * gVec z| ≤
            ((e1 * (pv.l1 + pv.eps) : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 176) := by
          rw [abs_mul, show (176 : ℕ) = 88 + 88 by rfl, pow_add, Nat.cast_mul]
          calc |gSc z - PSc| * |gVec z|
              ≤ ((e1 : ℝ) * (2 : ℝ)⁻¹ ^ 88) * (((pv.l1 + pv.eps : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 88) :=
                mul_le_mul (hSc.2 z hz1 hz2) hvec_sup (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have hb1 : |PSc * (gVec z - PVec)| ≤
            ((bsL1 [a] * pv.eps : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ 176) := by
          rw [abs_mul, show (176 : ℕ) = 88 + 88 by rfl, pow_add, Nat.cast_mul]
          calc |PSc| * |gVec z - PVec|
              ≤ ((bsL1 [a] : ℝ) * (2 : ℝ)⁻¹ ^ 88) * ((pv.eps : ℝ) * (2 : ℝ)⁻¹ ^ 88) :=
                mul_le_mul hPSc_abs (hVecT.2 z hz1 hz2) (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have h2pow : ((2 : ℝ)⁻¹ ^ 176) = 2 * ((2 : ℝ)⁻¹ ^ 177) := by rw [pow_succ]; ring
        calc |(gSc z - PSc) * gVec z + PSc * (gVec z - PVec)|
            ≤ |(gSc z - PSc) * gVec z| + |PSc * (gVec z - PVec)| := abs_add_le _ _
          _ ≤ _ := add_le_add ha1 hb1
          _ = _ := by rw [h2pow]; push_cast; ring
      have hP12 : PAcc + PSc * PVec =
          ((2 : ℝ)⁻¹ ^ 177) * ((P89 : ℝ) * evalChebAux 0 (cAcc.map toIntBS) z +
            (toIntBS twoA : ℝ) * evalChebAux 0 (pv.cTrim.map toIntBS) z) := by
        dsimp [PAcc, PSc, PVec, twoA]
        simp only [List.map_cons, List.map_nil, evalChebZ, evalChebAux, chebT_zero, mul_one,
          add_zero, toIntBS_bsNorm, toIntBS_bsMul, toIntBS_pos, Int.cast_mul,
          hP89]
        push_cast
        have h89 : ((2 : ℝ)⁻¹ ^ 177) * ((2 : ℝ) ^ 89) = (2 : ℝ)⁻¹ ^ 88 := by
          rw [show (177 : ℕ) = 88 + 89 by rfl, pow_add]
          have hc : ((2 : ℝ)⁻¹ ^ 89) * ((2 : ℝ) ^ 89) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          calc ((2 : ℝ)⁻¹ ^ 88 * (2 : ℝ)⁻¹ ^ 89) * (2 : ℝ) ^ 89
              = ((2 : ℝ)⁻¹ ^ 88) * (((2 : ℝ)⁻¹ ^ 89) * (2 : ℝ) ^ 89) := by ring
            _ = (2 : ℝ)⁻¹ ^ 88 := by rw [hc, mul_one]
        calc ((2 : ℝ)⁻¹ ^ 88) * evalChebAux 0 (cAcc.map toIntBS) z +
              (((2 : ℝ)⁻¹ ^ 88) * (toIntBS a : ℝ)) *
                (((2 : ℝ)⁻¹ ^ 88) * evalChebAux 0 (pv.cTrim.map toIntBS) z)
            = (((2 : ℝ)⁻¹ ^ 177) * ((2 : ℝ) ^ 89)) * evalChebAux 0 (cAcc.map toIntBS) z +
              ((2 : ℝ)⁻¹ ^ 177) * ((2 * (toIntBS a : ℝ)) *
                evalChebAux 0 (pv.cTrim.map toIntBS) z) := by
              rw [h89, show (177 : ℕ) = 88 + 88 + 1 by rfl, pow_add, pow_add, pow_one]; ring
          _ = _ := by ring
      have h89 : ((2 : ℝ)⁻¹ ^ 177) * (P89 : ℝ) = (2 : ℝ)⁻¹ ^ 88 := by
        rw [hP89, Nat.cast_pow, Nat.cast_ofNat, show (177 : ℕ) = 88 + 89 by rfl, pow_add]
        have hc : ((2 : ℝ)⁻¹ ^ 89) * ((2 : ℝ) ^ 89) = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
        calc ((2 : ℝ)⁻¹ ^ 88 * (2 : ℝ)⁻¹ ^ 89) * (2 : ℝ) ^ 89
            = ((2 : ℝ)⁻¹ ^ 88) * (((2 : ℝ)⁻¹ ^ 89) * (2 : ℝ) ^ 89) := by ring
          _ = (2 : ℝ)⁻¹ ^ 88 := by rw [hc, mul_one]
      have htrunc : |(PAcc + PSc * PVec) - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cOut.map toIntBS) z| ≤
          (remL1 : ℝ) * ((2 : ℝ)⁻¹ ^ 177) := by
        rw [hP12, ← h89]
        have hpull : ((2 : ℝ)⁻¹ ^ 177) * ((P89 : ℝ) * evalChebAux 0 (cAcc.map toIntBS) z +
              (toIntBS twoA : ℝ) * evalChebAux 0 (pv.cTrim.map toIntBS) z) -
            (((2 : ℝ)⁻¹ ^ 177) * (P89 : ℝ)) * evalChebZ (cOut.map toIntBS) z =
            ((2 : ℝ)⁻¹ ^ 177) *
              (((P89 : ℝ) * evalChebAux 0 (cAcc.map toIntBS) z +
                  (toIntBS twoA : ℝ) * evalChebAux 0 (pv.cTrim.map toIntBS) z) -
                (P89 : ℝ) * evalChebZ (cOut.map toIntBS) z) := by ring
        rw [hpull, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 177), mul_comm]
        exact mul_le_mul_of_nonneg_right hloop (by positivity)
      have htot_split : (gAcc z + gSc z * gVec z) -
          ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cOut.map toIntBS) z =
          (gAcc z - PAcc) + ((gSc z * gVec z - PSc * PVec) +
            ((PAcc + PSc * PVec) - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cOut.map toIntBS) z)) := by ring
      rw [htot_split, Nat.cast_add, add_mul, bsCeilDiv_eq]
      refine (abs_add_le _ _).trans (add_le_add (hAcc.2 z hz1 hz2) ?_)
      refine (abs_add_le _ _).trans ((add_le_add hpert htrunc).trans ?_)
      rw [← add_mul, ← Nat.cast_add, hP89, show (177 : ℕ) = 88 + 89 by rfl, pow_add]
      have hrew : (((2 * (e1 * (pv.l1 + pv.eps) + bsL1 [a] * pv.eps) + remL1 : ℕ) : ℝ) *
          ((2 : ℝ)⁻¹ ^ 88 * (2 : ℝ)⁻¹ ^ 89)) =
          ((((2 * (e1 * (pv.l1 + pv.eps) + bsL1 [a] * pv.eps) + remL1 : ℕ) : ℝ) /
            ((2 ^ 89 : ℕ) : ℝ)) * ((2 : ℝ)⁻¹ ^ 88)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow]; field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (le_ceilDivNat (by positivity)) (by positivity)
  · unfold tubeAddMul88ScalarPreGen
    have hVec_orig : InBSTubeZ 88 (pv.cTrim, pv.eps) gVec := hVecT
    exact hAcc.add (hSc.mul88Scalar nKeep hVec_orig)

attribute [irreducible] addScale89LoopGen addScaleTakeDivTail89Gen tubeAddMul88ScalarPreGen

theorem InBSTubeZ.addMul88ScalarPre (nKeep : ℕ) {wAcc tScalar : List BSInt × Nat}
    {pv : BSScalarVec1D} {gAcc gSc gVec : ℝ → ℝ}
    (hAcc : InBSTubeZ 88 wAcc gAcc) (hSc : InBSTubeZ 88 tScalar gSc)
    (hVec : ValidScalarVec1D pv gVec) :
    InBSTubeZ 88 (bsTubeAddMul88ScalarPre nKeep wAcc tScalar pv)
      (fun z => gAcc z + gSc z * gVec z) := by
  have heq : bsTubeAddMul88ScalarPre nKeep wAcc tScalar pv =
      tubeAddMul88ScalarPreGen bsP2_89 nKeep wAcc tScalar pv :=
    congrFun (congrFun (congrFun (congrFun bsTubeAddMul88ScalarPre_eq_gen nKeep) wAcc) tScalar) pv
  rw [heq]
  exact hAcc.addMul88ScalarPreGen bsP2_89_eq nKeep hSc hVec

/-! ### `bsPolyInt`, `bsPolyIntTube`, `bsPolyIntEndTube` & `bsMkLinT` -/

lemma bsFinishPolyInt_map (c0 : BSInt) (revHi : List BSInt) :
    (bsFinishPolyInt c0 revHi).map toIntBS =
      finishPolyInt (toIntBS c0) (revHi.map toIntBS) := by
  unfold bsFinishPolyInt finishPolyInt
  rw [bsRevPlain_eq, List.append_nil]
  have hm : (revHi.map toIntBS).reverse = revHi.reverse.map toIntBS := List.map_reverse.symm
  rw [hm]
  cases revHi.reverse <;> simp

lemma bsPolyIntStep_map (num : BSInt) (den : ℕ) :
    ∀ (cs : List BSInt) (idx : ℕ) (c0 : BSInt) (revHi : List BSInt),
      (bsPolyIntStep num den idx cs c0 revHi).map toIntBS =
        let res := polyIntStep (toIntBS num) den idx (cs.map toIntBS)
                     (toIntBS c0) (revHi.map toIntBS)
        finishPolyInt res.1 res.2
  | [], _, c0, revHi => bsFinishPolyInt_map c0 revHi
  | c :: cs, 0, c0, revHi => by
      set q := bsNorm (bsEdivNat (bsMul num c) den)
      change (bsPolyIntStep num den 1 cs (bsNorm (bsAdd c0 q)) (q :: revHi)).map toIntBS = _
      rw [bsPolyIntStep_map num den cs 1 (bsNorm (bsAdd c0 q)) (q :: revHi)]
      have hq : toIntBS q = (toIntBS num * toIntBS c) / (den : ℤ) := by
        simp [q]
      simp [polyIntStep, hq]
  | c :: cs, 1, c0, revHi => by
      set q := bsNorm (bsEdivNat (bsMul num c) (4 * den))
      change (bsPolyIntStep num den 2 cs (bsNorm (bsSub c0 q)) (q :: revHi)).map toIntBS = _
      rw [bsPolyIntStep_map num den cs 2 (bsNorm (bsSub c0 q)) (q :: revHi)]
      have hq : toIntBS q = (toIntBS num * toIntBS c) / (4 * (den : ℤ)) := by
        dsimp [q]; rw [toIntBS_bsNorm, toIntBS_bsEdivNat, toIntBS_bsMul]; push_cast; rfl
      simp [polyIntStep, hq]
  | c :: cs, m + 2, c0, revHi => by
      rcases revHi with _ | ⟨top1, _ | ⟨top2, rest⟩⟩
      · exact bsFinishPolyInt_map c0 []
      · exact bsFinishPolyInt_map c0 [top1]
      · set nc := bsMul num c
        set qHi := bsNorm (bsEdivNat nc ((2 * (m + 3)) * den))
        set qLo := bsEdivNat nc ((2 * (m + 1)) * den)
        set ncSgn := match Nat.beq ((m + 2) % 2) 0 with | true => nc | false => bsNeg nc
        set q0 := bsEdivNat ncSgn (((m + 1) * (m + 3)) * den)
        change (bsPolyIntStep num den (m + 3) cs (bsNorm (bsSub c0 q0))
          (qHi :: top1 :: bsNorm (bsSub top2 qLo) :: rest)).map toIntBS = _
        rw [bsPolyIntStep_map num den cs (m + 3) (bsNorm (bsSub c0 q0))
          (qHi :: top1 :: bsNorm (bsSub top2 qLo) :: rest)]
        have hsgn : toIntBS ncSgn =
            toIntBS num * (if (m + 2) % 2 == 0 then 1 else -1) * toIntBS c := by
          dsimp [ncSgn, nc]
          rcases Nat.mod_two_eq_zero_or_one (m + 2) with hm | hm
          · rw [hm]; simp
          · rw [hm]; simp
        have hq0 : toIntBS q0 =
            (toIntBS num * (if ((m + 2) % 2 == 0) = true then 1 else -1) * toIntBS c) /
              (((m : ℤ) + 1) * ((m : ℤ) + 3) * (den : ℤ)) := by
          dsimp [q0]; rw [toIntBS_bsEdivNat, hsgn]; push_cast; rfl
        have hqHi : toIntBS qHi = (toIntBS num * toIntBS c) / (2 * ((m : ℤ) + 3) * (den : ℤ)) := by
          dsimp [qHi, nc]; rw [toIntBS_bsNorm, toIntBS_bsEdivNat, toIntBS_bsMul]; push_cast; rfl
        have hqLo : toIntBS qLo = (toIntBS num * toIntBS c) / (2 * ((m : ℤ) + 1) * (den : ℤ)) := by
          dsimp [qLo, nc]; rw [toIntBS_bsEdivNat, toIntBS_bsMul]; push_cast; rfl
        simp only [List.map_cons, polyIntStep, toIntBS_bsNorm, toIntBS_bsSub]
        push_cast
        rw [hq0, hqHi, hqLo]

@[simp] lemma bsPolyInt_map (num : BSInt) (den : ℕ) (cs : List BSInt) :
    (bsPolyInt num den cs).map toIntBS = polyIntZ (toIntBS num) den (cs.map toIntBS) := by
  unfold bsPolyInt polyIntZ
  rw [bsPolyIntStep_map, forceIntListPairOpt_eq]
  rfl

theorem InBSTube1D.polyIntTube {γ : ℝ} (hγ : 0 < γ) {S : ℕ}
    (num : BSInt) {den : ℕ} (hden : 0 < den)
    {t : List BSInt × Nat} {f : ℝ → ℝ} (hf : InBSTube1D S γ t f) :
    InBSTube1D S γ (bsPolyIntTube num den t)
      (fun τ => (((toIntBS num : ℝ) / (den : ℝ)) * (2 / γ)) * ∫ s in (0 : ℝ)..τ, f s) := by
  rcases t with ⟨cs, eps⟩
  unfold bsPolyIntTube InBSTube1D
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.add_eq, Nat.mul_eq]
  rw [bsPolyInt_map, bsCeilDiv_eq, ← natAbs_toIntBS]
  have h := inChebTube_polyIntZ hγ hf (toIntBS num) hden
  have hlen : (cs.map toIntBS).length = cs.length := List.length_map _
  rwa [hlen] at h

lemma finishPolyInt_sum (c0 : ℤ) (rev : List ℤ) :
    (finishPolyInt c0 rev).sum = c0 + rev.sum := by
  unfold finishPolyInt
  have hrev_sum : rev.reverse.sum = rev.sum := List.sum_reverse rev
  cases h : rev.reverse with
  | nil =>
      rw [h] at hrev_sum; simp at hrev_sum; simp [← hrev_sum]
  | cons a0 rest =>
      rw [h] at hrev_sum; simp only [List.sum_cons] at hrev_sum ⊢; omega

lemma bsPolyIntEndStep_spec (num : BSInt) (den : ℕ) :
    ∀ (cs : List BSInt) (idx : ℕ) (tot : BSInt) (len : ℕ) (c0 : ℤ) (rev : List ℤ),
      rev.length = idx + 1 →
      let step := bsPolyIntEndStep num den idx cs tot len
      let pRes := polyIntStep (toIntBS num) den idx (cs.map toIntBS) c0 rev
      step.2 = len + cs.length ∧
      toIntBS step.1 + (c0 + rev.sum) = toIntBS tot + (pRes.1 + pRes.2.sum)
  | [], _, tot, len, c0, rev, _ => ⟨by simp [bsPolyIntEndStep], by simp [bsPolyIntEndStep, polyIntStep]⟩
  | c :: cs, 0, tot, len, c0, rev, hlen => by
      set q := bsEdivNat (bsMul num c) den
      have hst0 : bsPolyIntEndStep num den 0 (c :: cs) tot len =
          bsPolyIntEndStep num den 1 cs (bsNorm (bsAdd tot (bsMul (.pos 2) q))) (len + 1) := rfl
      dsimp only; rw [hst0]
      have hq : toIntBS q = (toIntBS num * toIntBS c) / (den : ℤ) := by simp [q]
      rcases bsPolyIntEndStep_spec num den cs 1 (bsNorm (bsAdd tot (bsMul (.pos 2) q))) (len + 1)
        (c0 + toIntBS q) (toIntBS q :: rev) (by simp [hlen]) with ⟨hl, hs⟩
      refine ⟨by simp only [List.length_cons, hl]; omega, ?_⟩
      simp only [List.map_cons, polyIntStep, ← hq]
      simp only [toIntBS_bsNorm, toIntBS_bsAdd, toIntBS_bsMul, toIntBS_pos, List.sum_cons] at hs
      push_cast at hs ⊢; linarith
  | c :: cs, 1, tot, len, c0, rev, hlen => by
      set q : ℤ := (toIntBS num * toIntBS c) / (4 * (den : ℤ))
      have hst1 : bsPolyIntEndStep num den 1 (c :: cs) tot len =
          bsPolyIntEndStep num den 2 cs tot (len + 1) := rfl
      dsimp only; rw [hst1]
      rcases bsPolyIntEndStep_spec num den cs 2 tot (len + 1)
        (c0 - q) (q :: rev) (by simp [hlen]) with ⟨hl, hs⟩
      refine ⟨by simp only [List.length_cons, hl]; omega, ?_⟩
      simp only [List.map_cons, polyIntStep]
      push_cast
      simp only [List.sum_cons] at hs
      dsimp [q] at hs
      linarith
  | c :: cs, m + 2, tot, len, c0, rev, hlen => by
      rcases rev with _ | ⟨top1, _ | ⟨top2, rest⟩⟩
      · simp at hlen
      · simp at hlen
      · set nc := bsMul num c
        set qHi := bsEdivNat nc ((2 * (m + 3)) * den)
        set qLo := bsEdivNat nc ((2 * (m + 1)) * den)
        set ncSgn := match Nat.beq ((m + 2) % 2) 0 with | true => nc | false => bsNeg nc
        set q0 := bsEdivNat ncSgn (((m + 1) * (m + 3)) * den)
        set delta := bsSub (bsSub qHi qLo) q0
        have hstm : bsPolyIntEndStep num den (m + 2) (c :: cs) tot len =
            bsPolyIntEndStep num den (m + 3) cs (bsNorm (bsAdd tot delta)) (len + 1) := rfl
        dsimp only; rw [hstm]
        have hsgn : toIntBS ncSgn =
            toIntBS num * (if (m + 2) % 2 == 0 then 1 else -1) * toIntBS c := by
          dsimp [ncSgn, nc]
          rcases Nat.mod_two_eq_zero_or_one (m + 2) with hm | hm
          · rw [hm]; simp
          · rw [hm]; simp
        have hq0 : toIntBS q0 =
            (toIntBS num * (if ((m + 2) % 2 == 0) = true then 1 else -1) * toIntBS c) /
              (((m : ℤ) + 1) * ((m : ℤ) + 3) * (den : ℤ)) := by
          dsimp [q0]; rw [toIntBS_bsEdivNat, hsgn]; push_cast; rfl
        have hqHi : toIntBS qHi = (toIntBS num * toIntBS c) / (2 * ((m : ℤ) + 3) * (den : ℤ)) := by
          dsimp [qHi, nc]; rw [toIntBS_bsEdivNat, toIntBS_bsMul]; push_cast; rfl
        have hqLo : toIntBS qLo = (toIntBS num * toIntBS c) / (2 * ((m : ℤ) + 1) * (den : ℤ)) := by
          dsimp [qLo, nc]; rw [toIntBS_bsEdivNat, toIntBS_bsMul]; push_cast; rfl
        rcases bsPolyIntEndStep_spec num den cs (m + 3) (bsNorm (bsAdd tot delta)) (len + 1)
          (c0 - toIntBS q0) (toIntBS qHi :: top1 :: (top2 - toIntBS qLo) :: rest)
          (by simp at hlen ⊢; omega) with ⟨hl, hs⟩
        refine ⟨by simp only [List.length_cons, hl]; omega, ?_⟩
        simp only [List.map_cons, polyIntStep]
        push_cast
        rw [← hq0, ← hqHi, ← hqLo]
        dsimp [delta] at hs ⊢
        simp only [toIntBS_bsNorm, toIntBS_bsAdd, toIntBS_bsSub] at hs
        linarith

theorem InBSTube1D.polyIntEndTube {γ : ℝ} (hγ : 0 < γ) {S : ℕ}
    (num : BSInt) {den : ℕ} (hden : 0 < den)
    {t : List BSInt × Nat} {f : ℝ → ℝ} (hf : InBSTube1D S γ t f) :
    InBSTubeZ S (bsPolyIntEndTube num den t)
      (fun _ => (((toIntBS num : ℝ) / (den : ℝ)) * (2 / γ)) * ∫ s in (0 : ℝ)..γ, f s) := by
  have hp := (hf.polyIntTube hγ num hden).toZ hγ
  have hend := hp.evalAtEnd
  have hγ_end : γ * ((1 : ℝ) + 1) / 2 = γ := by ring
  rcases t with ⟨cs, eps⟩
  rcases bsPolyIntEndStep_spec num den cs 0 (.pos 0) 0 0 [0] rfl with ⟨hlen, hsum⟩
  simp only [List.sum_cons, List.sum_nil, add_zero, zero_add, toIntBS_pos] at hlen hsum
  have htot_eq : toIntBS (bsPolyIntEndStep num den 0 cs (.pos 0) 0).1 =
      ((bsPolyInt num den cs).map toIntBS).sum := by
    rw [bsPolyInt_map]
    unfold polyIntZ
    rw [forceIntListPairOpt_eq]; dsimp only
    rw [finishPolyInt_sum]
    simpa using hsum
  unfold bsPolyIntEndTube
  try dsimp only
  rcases hst : bsPolyIntEndStep num den 0 cs (.pos 0) 0 with ⟨tot, len⟩
  rw [hst] at hlen htot_eq
  try dsimp only at hlen htot_eq ⊢
  refine ⟨continuous_const, fun z hz1 hz2 => ?_⟩
  have hpt := hend.2 z hz1 hz2
  unfold bsTubeEvalAtEnd bsPolyIntTube at hpt
  rw [hγ_end] at hpt
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd, Nat.add_eq, Nat.mul_eq,
    List.map_cons, List.map_nil, toIntBS_bsNorm, toIntBS_bsSum, evalChebZ, evalChebAux, chebT_zero,
    mul_one, add_zero] at hpt ⊢
  rwa [hlen, htot_eq]

def mkLinTGen (P88 gNum gDen : Nat) : List BSInt × Nat :=
  let num := Nat.mul gNum P88
  let den2 := Nat.mul 2 gDen
  let c := Nat.div num den2
  let rem := Nat.sub num (Nat.mul den2 c)
  fOptBind (bsForceTube1DOpt ([.pos c, .pos c], Nat.mul 2 (bsCeilDiv rem den2))) ([], 0) fun r => r

lemma bsMkLinT_eq_gen (gNum gDen : ℕ) :
    bsMkLinT gNum gDen = mkLinTGen (bsFastPow2 88) gNum gDen := rfl

theorem InBSTube1D.mkLinTGen_spec {P88 gNum gDen : ℕ} (hP88 : P88 = 2 ^ 88)
    (hNum : 0 < gNum) (hDen : 0 < gDen) :
    InBSTube1D 88 ((gNum : ℝ) / (gDen : ℝ)) (mkLinTGen P88 gNum gDen) (fun x => x) := by
  have hγ : 0 < (gNum : ℝ) / (gDen : ℝ) := div_pos (Nat.cast_pos.mpr hNum) (Nat.cast_pos.mpr hDen)
  unfold mkLinTGen InBSTube1D
  refine ⟨continuous_id, fun x hx => ?_⟩
  simp only [fOptBind_bsForceTube1DOpt_fst_map, fOptBind_bsForceTube1DOpt_snd,
    Nat.mul_eq, Nat.sub_eq]
  set num := gNum * P88
  set den2 := 2 * gDen
  set cNat := num / den2
  set rem := num - den2 * cNat
  have hden2 : 0 < den2 := Nat.mul_pos (by norm_num) hDen
  have hdiv : den2 * cNat + num % den2 = num := Nat.div_add_mod num den2
  have hrem_eq : rem = num % den2 := by
    dsimp [rem]; conv_lhs => rw [← hdiv]
    exact Nat.add_sub_cancel_left (den2 * cNat) (num % den2)
  unfold evalChebScaled
  set z := 2 * (x / ((gNum : ℝ) / (gDen : ℝ))) - 1
  have hz1 : -1 ≤ z := by
    have h0 : 0 ≤ x / ((gNum : ℝ) / (gDen : ℝ)) := div_nonneg hx.1 hγ.le
    dsimp [z]; linarith
  have hz2 : z ≤ 1 := by
    have h1 : x / ((gNum : ℝ) / (gDen : ℝ)) ≤ 1 := (div_le_one hγ).mpr hx.2
    dsimp [z]; linarith
  change |x - (2 : ℝ)⁻¹ ^ 88 * evalChebZ ([BSInt.pos cNat, BSInt.pos cNat].map toIntBS) z| ≤
    ((2 * bsCeilDiv rem den2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ 88
  have hev : evalChebZ ([BSInt.pos cNat, BSInt.pos cNat].map toIntBS) z =
      (cNat : ℝ) * (1 + z) := by
    simp [evalChebZ, evalChebAux, chebT]; ring
  rw [hev, bsCeilDiv_eq]
  have hx_eq : x = ((2 : ℝ)⁻¹ ^ 88) * (((num : ℝ) / (den2 : ℝ)) * (1 + z)) := by
    dsimp [num, den2, z]
    rw [hP88, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    have hgN : (gNum : ℝ) ≠ 0 := (Nat.cast_pos.mpr hNum).ne'
    have hgD : (gDen : ℝ) ≠ 0 := (Nat.cast_pos.mpr hDen).ne'
    rw [inv_pow]
    field_simp [hgN, hgD]
    ring
  have hnum_split : (num : ℝ) / (den2 : ℝ) - (cNat : ℝ) = (rem : ℝ) / (den2 : ℝ) := by
    have hR : (den2 : ℝ) * (cNat : ℝ) + (rem : ℝ) = (num : ℝ) := by
      rw [hrem_eq]; exact_mod_cast hdiv
    have hd0 : (den2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hden2).ne'
    field_simp [hd0]; linarith
  have hdiff : x - ((2 : ℝ)⁻¹ ^ 88) * ((cNat : ℝ) * (1 + z)) =
      ((2 : ℝ)⁻¹ ^ 88) * (((rem : ℝ) / (den2 : ℝ)) * (1 + z)) := by
    conv_lhs => rw [hx_eq]
    rw [← hnum_split]; ring
  rw [hdiff, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 88),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (rem : ℝ) / (den2 : ℝ)),
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + z), mul_comm ((2 : ℝ)⁻¹ ^ 88),
    Nat.cast_mul (2 : ℕ) (ceilDivNat rem den2), Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ((rem : ℝ) / (den2 : ℝ)) * (1 + z)
      ≤ (ceilDivNat rem den2 : ℝ) * 2 :=
        mul_le_mul (le_ceilDivNat hden2) (by linarith) (by linarith) (Nat.cast_nonneg _)
    _ = 2 * (ceilDivNat rem den2 : ℝ) := mul_comm _ _

attribute [irreducible] mkLinTGen

theorem InBSTube1D.mkLinT {gNum gDen : ℕ} (hNum : 0 < gNum) (hDen : 0 < gDen) :
    InBSTube1D 88 ((gNum : ℝ) / (gDen : ℝ)) (bsMkLinT gNum gDen) (fun x => x) := by
  rw [bsMkLinT_eq_gen]
  exact InBSTube1D.mkLinTGen_spec (bsFastPow2_eq 88) hNum hDen



end

end TruthMines.UnconditionalPrimeGaps
