module

public import TruthMines.Results.PlanarSignUncertainty.Definitions

/-!
# Pure-Kernel Rational Polynomial Arithmetic and Shifted Ray-SOS Positivity Engine

This module provides computable rational coefficient-list operations (`polyAdd`, `polyScale`,
`polyShiftX`, `polyMul`, `polyCompLinear`) together with their exact `hornerRat` homomorphisms
into `ℝ`, and proves the pure-kernel shifted sum-of-squares ray-positivity transfer theorem
`radialGaussian_nonneg_outside_of_list_sos`.

Any rational radial polynomial `P(t)` whose affine rescaling `P(T₀ + S · v)` agrees as a `List ℚ`
with `A(v)² + v · B(v)² + η(v)` where all coefficients of `η` are nonnegative is certified
nonnegative on `[T₀, ∞)` (and hence `P(2π ‖x‖₂²) e^{-π ‖x‖₂²} ≥ 0` for all `‖x‖₂ ≥ R` when
`T₀ ≤ 2π R²`) using pure kernel reduction without `native_decide`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.PlanarSignUncertainty

/-- Horner evaluation of a rational coefficient list `[c₀, c₁, …, cₙ]` at `x : ℝ`. -/
def hornerRat : List ℚ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * hornerRat cs x

@[simp]
theorem hornerRat_nil (x : ℝ) : hornerRat [] x = 0 := rfl

@[simp]
theorem hornerRat_cons (c : ℚ) (cs : List ℚ) (x : ℝ) :
    hornerRat (c :: cs) x = (c : ℝ) + x * hornerRat cs x := rfl

/-- Coefficientwise addition of rational polynomial lists. -/
def polyAdd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

theorem hornerRat_polyAdd (p q : List ℚ) (x : ℝ) :
    hornerRat (polyAdd p q) x = hornerRat p x + hornerRat q x := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b bs =>
      simp only [polyAdd, hornerRat_cons, ih bs, Rat.cast_add]
      ring

/-- Scalar multiplication of a rational polynomial list by `s : ℚ`. -/
def polyScale (s : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => (s * c) :: polyScale s cs

theorem hornerRat_polyScale (s : ℚ) (p : List ℚ) (x : ℝ) :
    hornerRat (polyScale s p) x = (s : ℝ) * hornerRat p x := by
  induction p with
  | nil => simp [polyScale]
  | cons c cs ih =>
    simp only [polyScale, hornerRat_cons, ih, Rat.cast_mul]
    ring

/-- Multiplication of a rational polynomial list by the indeterminate (`v * P(v)`). -/
def polyShiftX (p : List ℚ) : List ℚ :=
  0 :: p

theorem hornerRat_polyShiftX (p : List ℚ) (x : ℝ) :
    hornerRat (polyShiftX p) x = x * hornerRat p x := by
  simp [polyShiftX]

/-- Cauchy product of two rational polynomial lists. -/
def polyMul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (polyShiftX (polyMul as q))

theorem hornerRat_polyMul (p q : List ℚ) (x : ℝ) :
    hornerRat (polyMul p q) x = hornerRat p x * hornerRat q x := by
  induction p with
  | nil => simp [polyMul]
  | cons a as ih =>
    simp only [polyMul, hornerRat_polyAdd, hornerRat_polyScale, hornerRat_polyShiftX,
      hornerRat_cons, ih]
    ring

/-- Composition `P(a + b · v)` of a rational polynomial list `P` with the affine linear polynomial
`[a, b]`. -/
def polyCompLinear (a b : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: cs => polyAdd [c] (polyMul [a, b] (polyCompLinear a b cs))

theorem hornerRat_polyCompLinear (a b : ℚ) (p : List ℚ) (v : ℝ) :
    hornerRat (polyCompLinear a b p) v = hornerRat p ((a : ℝ) + (b : ℝ) * v) := by
  induction p with
  | nil => simp [polyCompLinear]
  | cons c cs ih =>
    simp only [polyCompLinear, hornerRat_polyAdd, hornerRat_polyMul, hornerRat_cons,
      hornerRat_nil, ih]
    ring

theorem hornerRat_nonneg_of_nonneg (cs : List ℚ) {x : ℝ}
    (hcs : ∀ c ∈ cs, (0 : ℚ) ≤ c) (hx : 0 ≤ x) :
    0 ≤ hornerRat cs x := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [hornerRat_cons]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcs c List.mem_cons_self
    have hrest : 0 ≤ hornerRat rest x :=
      ih (fun d hd => hcs d (List.mem_cons_of_mem c hd))
    nlinarith

/-- Coefficientwise subtraction `p - q` of rational polynomial lists. -/
def polySub (p q : List ℚ) : List ℚ :=
  polyAdd p (polyScale (-1) q)

theorem hornerRat_polySub (p q : List ℚ) (x : ℝ) :
    hornerRat (polySub p q) x = hornerRat p x - hornerRat q x := by
  simp only [polySub, hornerRat_polyAdd, hornerRat_polyScale, Rat.cast_neg, Rat.cast_one]
  ring

/-- **Pure-Kernel Shifted SOS Remainder Certificate Theorem**:
Given rational polynomial lists `P`, `A`, `B` and parameters `T₀, S : ℚ` with `0 < S` and
`T₀ ≤ 2π R²`, define the exact remainder list
`η := polySub (polyCompLinear T₀ S P) (polyAdd (polyMul A A) (polyShiftX (polyMul B B)))`.
If every coefficient of `η` is nonnegative, then
`P(2π ‖x‖₂²) e^{-π ‖x‖₂²} ≥ 0` for all `x ∈ ℝ²` with `‖x‖₂ ≥ R`. -/
theorem radialGaussian_nonneg_outside_of_list_sos
    {P A B : List ℚ} {T₀ S : ℚ} {R : ℝ}
    (hR : 0 ≤ R) (hS : (0 : ℚ) < S)
    (hT₀ : (T₀ : ℝ) ≤ 2 * Real.pi * R ^ 2)
    (hη : ∀ c ∈ polySub (polyCompLinear T₀ S P)
      (polyAdd (polyMul A A) (polyShiftX (polyMul B B))), (0 : ℚ) ≤ c) :
    EventuallyNonnegOutside
      (fun x : Plane => hornerRat P (2 * Real.pi * planarNormSq x) *
        Real.exp (-Real.pi * planarNormSq x)) R := by
  intro x hx
  have hsq : R ^ 2 ≤ planarNormSq x := sq_le_planarNormSq_of_le_planarNorm hR hx
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have ht : (T₀ : ℝ) ≤ 2 * Real.pi * planarNormSq x :=
    le_trans hT₀ (mul_le_mul_of_nonneg_left hsq hpi)
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set v : ℝ := (2 * Real.pi * planarNormSq x - (T₀ : ℝ)) / (S : ℝ)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht) (le_of_lt hSR)
  have htv : 2 * Real.pi * planarNormSq x = (T₀ : ℝ) + (S : ℝ) * v := by
    dsimp [v]
    field_simp [ne_of_gt hSR]
    ring
  have hrem : 0 ≤ hornerRat
      (polySub (polyCompLinear T₀ S P) (polyAdd (polyMul A A) (polyShiftX (polyMul B B)))) v :=
    hornerRat_nonneg_of_nonneg _ hη hv
  rw [hornerRat_polySub, hornerRat_polyCompLinear, hornerRat_polyAdd,
    hornerRat_polyMul, hornerRat_polyShiftX, hornerRat_polyMul] at hrem
  have hP : 0 ≤ hornerRat P (2 * Real.pi * planarNormSq x) := by
    rw [htv]
    have hA : 0 ≤ hornerRat A v * hornerRat A v := mul_self_nonneg _
    have hB : 0 ≤ v * (hornerRat B v * hornerRat B v) := mul_nonneg hv (mul_self_nonneg _)
    linarith
  exact mul_nonneg hP (Real.exp_nonneg _)

/-! ## Fast Kernel `List ℕ` Signed-Split Polynomial Arithmetic and Divide-and-Conquer Homogenization

To evaluate degree-120 shifted sum-of-squares certificates directly inside Lean's kernel within
default heartbeat budgets (with zero `native_decide` and zero `Rat` GCD normalization), we
represent signed integer polynomials as pairs `(pPos, pNeg)` of `List ℕ` coefficient lists using
only native GMP `Nat` primitives (`Nat.add`, `Nat.mul`, `Nat.ble`, `Nat.beq`), together with a
depth-`m` divide-and-conquer homogenized affine composition `homogWithTowerNat`. -/

/-- Horner evaluation of a natural-number coefficient list `[c₀, c₁, …, cₙ]` at `x : ℝ`. -/
def hornerNat : List ℕ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * hornerNat cs x

@[simp]
theorem hornerNat_nil (x : ℝ) : hornerNat [] x = 0 := rfl

@[simp]
theorem hornerNat_cons (c : ℕ) (cs : List ℕ) (x : ℝ) :
    hornerNat (c :: cs) x = (c : ℝ) + x * hornerNat cs x := rfl

/-- Coefficientwise addition of `List ℕ` polynomials using `Nat.add`. -/
def polyAddNat : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => Nat.add a b :: polyAddNat as bs

theorem hornerNat_polyAddNat (p q : List ℕ) (x : ℝ) :
    hornerNat (polyAddNat p q) x = hornerNat p x + hornerNat q x := by
  induction p generalizing q with
  | nil => simp [polyAddNat]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddNat]
    | cons b bs =>
      have hadd : (Nat.add a b : ℕ) = a + b := rfl
      simp only [polyAddNat, hornerNat_cons, hadd, ih bs, Nat.cast_add]
      ring

/-- Scalar multiplication of a `List ℕ` polynomial by `s : ℕ` using `Nat.mul`. -/
def polyScaleNat (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => Nat.mul s c :: polyScaleNat s cs

theorem hornerNat_polyScaleNat (s : ℕ) (p : List ℕ) (x : ℝ) :
    hornerNat (polyScaleNat s p) x = (s : ℝ) * hornerNat p x := by
  induction p with
  | nil => simp [polyScaleNat]
  | cons c cs ih =>
    have hmul : (Nat.mul s c : ℕ) = s * c := rfl
    simp only [polyScaleNat, hornerNat_cons, hmul, ih, Nat.cast_mul]
    ring

/-- Multiplication of a `List ℕ` polynomial by the indeterminate (`x * P(x)`). -/
def polyShiftXNat (p : List ℕ) : List ℕ :=
  0 :: p

theorem hornerNat_polyShiftXNat (p : List ℕ) (x : ℝ) :
    hornerNat (polyShiftXNat p) x = x * hornerNat p x := by
  simp [polyShiftXNat]

/-- Sparse-aware Cauchy product of `List ℕ` polynomials using `Nat.beq`, `Nat.mul`, and `Nat.add`. -/
def polyMulNat : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, q =>
    match Nat.beq a 0 with
    | true => polyShiftXNat (polyMulNat as q)
    | false => polyAddNat (polyScaleNat a q) (polyShiftXNat (polyMulNat as q))

theorem hornerNat_polyMulNat (p q : List ℕ) (x : ℝ) :
    hornerNat (polyMulNat p q) x = hornerNat p x * hornerNat q x := by
  induction p with
  | nil => simp [polyMulNat]
  | cons a as ih =>
    unfold polyMulNat
    cases h : Nat.beq a 0
    · simp only [hornerNat_polyAddNat, hornerNat_polyScaleNat, hornerNat_polyShiftXNat,
        hornerNat_cons, ih]
      ring
    · have ha : a = 0 := Nat.eq_of_beq_eq_true h
      subst ha
      simp only [hornerNat_polyShiftXNat, ih, hornerNat_cons, Nat.cast_zero, zero_add]
      ring

/-- Boolean test that every coefficient in a `List ℕ` is `0`. -/
def listNatAllZero : List ℕ → Bool
  | [] => true
  | a :: as => Nat.beq a 0 && listNatAllZero as

theorem hornerNat_eq_zero_of_allZero {p : List ℕ} (h : listNatAllZero p = true) (x : ℝ) :
    hornerNat p x = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [listNatAllZero, Bool.and_eq_true] at h
    have ha : a = 0 := Nat.eq_of_beq_eq_true h.1
    subst ha
    simp [ih h.2]

/-- Exact elementwise equality test on `List ℕ` via `Nat.beq`. -/
def listNatEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && listNatEq as bs
  | _, _ => false

theorem eq_of_listNatEq {p q : List ℕ} (h : listNatEq p q = true) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp [listNatEq] at h
  | cons a as ih =>
    cases q with
    | nil => simp [listNatEq] at h
    | cons b bs =>
      simp only [listNatEq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

/-- Polynomial coefficient equality on `List ℕ` modulo trailing zeros. -/
def listNatPolyEq : List ℕ → List ℕ → Bool
  | [], q => listNatAllZero q
  | p, [] => listNatAllZero p
  | a :: as, b :: bs => Nat.beq a b && listNatPolyEq as bs

theorem hornerNat_eq_of_listNatPolyEq {p q : List ℕ}
    (h : listNatPolyEq p q = true) (x : ℝ) :
    hornerNat p x = hornerNat q x := by
  induction p generalizing q with
  | nil =>
    simp only [listNatPolyEq] at h
    simp [hornerNat_eq_zero_of_allZero h x]
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [listNatPolyEq] at h
      have h0 : hornerNat (a :: as) x = 0 := hornerNat_eq_zero_of_allZero h x
      simpa using h0
    | cons b bs =>
      simp only [listNatPolyEq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, hornerNat_cons, hornerNat_cons, ih h.2]

/-- Coefficientwise domination `p_k ≤ q_k` for all `k` on `List ℕ` (treating missing trailing
entries as `0`). -/
def listNatLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: as, [] => Nat.beq a 0 && listNatLe as []
  | a :: as, b :: bs => Nat.ble a b && listNatLe as bs

theorem hornerNat_le_of_listNatLe {p q : List ℕ}
    (h : listNatLe p q = true) {x : ℝ} (hx : 0 ≤ x) :
    hornerNat p x ≤ hornerNat q x := by
  induction p generalizing q with
  | nil =>
    simp only [hornerNat_nil]
    induction q with
    | nil => simp
    | cons b bs ihq =>
      simp only [hornerNat_cons]
      have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      have hbs : 0 ≤ hornerNat bs x := ihq rfl
      nlinarith
  | cons a as ih =>
    cases q with
    | nil =>
      simp only [listNatLe, Bool.and_eq_true] at h
      have ha : a = 0 := Nat.eq_of_beq_eq_true h.1
      subst ha
      have has : hornerNat as x ≤ 0 := by simpa using ih h.2
      have hmul : x * hornerNat as x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx has
      simpa using hmul
    | cons b bs =>
      simp only [listNatLe, Bool.and_eq_true] at h
      have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h.1
      have has : hornerNat as x ≤ hornerNat bs x := ih h.2
      simp only [hornerNat_cons]
      nlinarith

/-- Pad or truncate a `List ℕ` polynomial with trailing zeros to length `n`. -/
def padZerosNat : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n + 1, [] => 0 :: padZerosNat n []
  | n + 1, c :: cs => c :: padZerosNat n cs

theorem length_padZerosNat (n : ℕ) (p : List ℕ) :
    (padZerosNat n p).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p <;> simp [padZerosNat, ih]

theorem hornerNat_padZerosNat_zero (n : ℕ) (x : ℝ) :
    hornerNat (padZerosNat n []) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [padZerosNat, ih]

theorem hornerNat_padZerosNat {n : ℕ} {p : List ℕ} (hp : p.length ≤ n) (x : ℝ) :
    hornerNat (padZerosNat n p) x = hornerNat p x := by
  induction p generalizing n with
  | nil => simp [hornerNat_padZerosNat_zero]
  | cons c cs ih =>
    cases n with
    | zero => simp at hp
    | succ n =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hp
      simp [padZerosNat, ih hp]

theorem hornerNat_take_add_drop {n : ℕ} {p : List ℕ} (hp : n ≤ p.length) (x : ℝ) :
    hornerNat p x = hornerNat (p.take n) x + x ^ n * hornerNat (p.drop n) x := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    cases p with
    | nil => simp at hp
    | cons c cs =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hp
      simp only [List.take_succ_cons, List.drop_succ_cons, hornerNat_cons, ih hp, pow_succ']
      ring

/-- Half-block size `halfOf 0 = 0`, `halfOf (m + 1) = 2 ^ m` for divide-and-conquer
homogenization. -/
def halfOf : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ m

theorem halfOf_succ_div_two (m : ℕ) : Nat.div (halfOf (m + 1)) 2 = halfOf m := by
  have hdiv : ∀ a : ℕ, Nat.div a 2 = a / 2 := fun _ => rfl
  rw [hdiv]
  cases m with
  | zero => rfl
  | succ k =>
    simp [halfOf, pow_succ]

/-- Top-down validator for reversed power-of-two towers
`tsRev = [(a + b v)^(2^(m-1)), …, (a + b v)^1]` and `dsRev = [d^(2^(m-1)), …, d^1]`. -/
def validRevTowersNat (d a b : ℕ) : ℕ → List (List ℕ) → List ℕ → Bool
  | 0, [], [] => true
  | 1, [t0], [d0] => listNatEq t0 [a, b] && Nat.beq d0 d
  | m + 2, tk :: tprev :: ts, dk :: dprev :: ds =>
    listNatEq (polyMulNat tprev tprev) tk &&
    Nat.beq (Nat.mul dprev dprev) dk &&
    validRevTowersNat d a b (m + 1) (tprev :: ts) (dprev :: ds)
  | _, _, _ => false

theorem validRevTowersNat_zero {d a b : ℕ} {tsRev : List (List ℕ)} {dsRev : List ℕ}
    (h : validRevTowersNat d a b 0 tsRev dsRev = true) :
    tsRev = [] ∧ dsRev = [] := by
  cases tsRev with
  | nil =>
    cases dsRev with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp [validRevTowersNat] at h
  | cons _ _ => simp [validRevTowersNat] at h

theorem validRevTowersNat_succ {d a b m : ℕ} {tsRev : List (List ℕ)} {dsRev : List ℕ}
    (h : validRevTowersNat d a b (m + 1) tsRev dsRev = true) :
    ∃ tk ts dk ds,
      tsRev = tk :: ts ∧
      dsRev = dk :: ds ∧
      validRevTowersNat d a b m ts ds = true ∧
      (dk : ℝ) = (d : ℝ) ^ (2 ^ m) ∧
      (∀ v : ℝ, hornerNat tk v = ((a : ℝ) + (b : ℝ) * v) ^ (2 ^ m)) := by
  induction m generalizing tsRev dsRev with
  | zero =>
    match tsRev, dsRev with
    | [t0], [d0] =>
      simp only [validRevTowersNat, Bool.and_eq_true] at h
      have ht0 : t0 = [a, b] := eq_of_listNatEq h.1
      have hd0 : d0 = d := Nat.eq_of_beq_eq_true h.2
      refine ⟨t0, [], d0, [], rfl, rfl, rfl, ?_, ?_⟩
      · simp [hd0]
      · intro v
        simp [ht0]
        ring
    | [], _ => simp [validRevTowersNat] at h
    | _ :: _, [] => simp [validRevTowersNat] at h
    | _ :: _ :: _, [_] => simp [validRevTowersNat] at h
    | [_], _ :: _ :: _ => simp [validRevTowersNat] at h
    | _ :: _ :: _, _ :: _ :: _ => simp [validRevTowersNat] at h
  | succ k ih =>
    match tsRev, dsRev with
    | tk :: tprev :: ts, dk :: dprev :: ds =>
      simp only [validRevTowersNat, Bool.and_eq_true] at h
      obtain ⟨⟨htk_eq, hdk_eq⟩, hrest⟩ := h
      have htk : polyMulNat tprev tprev = tk := eq_of_listNatEq htk_eq
      have hdk : dprev * dprev = dk := Nat.eq_of_beq_eq_true hdk_eq
      obtain ⟨tp, ts', dp, ds', hts_eq, hds_eq, _, hdp_val, htp_val⟩ := ih hrest
      injection hts_eq with htp_eq _
      injection hds_eq with hdp_eq _
      subst htp_eq hdp_eq
      refine ⟨tk, tprev :: ts, dk, dprev :: ds, rfl, rfl, hrest, ?_, ?_⟩
      · rw [← hdk, Nat.cast_mul, hdp_val, pow_succ, pow_mul, sq]
      · intro v
        rw [← htk, hornerNat_polyMulNat, htp_val v, pow_succ, pow_mul, sq]
    | [], _ => simp [validRevTowersNat] at h
    | [_], _ => simp [validRevTowersNat] at h
    | _ :: _ :: _, [] => simp [validRevTowersNat] at h
    | _ :: _ :: _, [_] => simp [validRevTowersNat] at h

/-- Divide-and-conquer homogenized affine composition `d^(2^m - 1) P((a + b v) / d)` on `List ℕ`
putting the recursive result in the first argument of `polyMulNat` and the pre-verified tower
polynomial `tk` in the second argument. -/
def homogWithTowerNat : List (List ℕ) → List ℕ → ℕ → List ℕ → List ℕ
  | [], _, _, [] => [0]
  | [], _, _, c :: _ => [c]
  | tk :: ts, dk :: ds, half, p =>
    let h2 := Nat.div half 2
    polyAddNat
      (polyScaleNat dk (homogWithTowerNat ts ds h2 (p.take half)))
      (polyMulNat (homogWithTowerNat ts ds h2 (p.drop half)) tk)
  | _, _, _, _ => []

theorem hornerNat_homogWithTowerNat {d a b m : ℕ}
    {tsRev : List (List ℕ)} {dsRev : List ℕ} {p : List ℕ}
    (hd : 0 < d)
    (hvalid : validRevTowersNat d a b m tsRev dsRev = true)
    (hlen : p.length = 2 ^ m) (v : ℝ) :
    hornerNat (homogWithTowerNat tsRev dsRev (halfOf m) p) v =
      (d : ℝ) ^ (2 ^ m - 1) * hornerNat p (((a : ℝ) + (b : ℝ) * v) / (d : ℝ)) := by
  induction m generalizing tsRev dsRev p with
  | zero =>
    obtain ⟨rfl, rfl⟩ := validRevTowersNat_zero hvalid
    cases p with
    | nil => simp at hlen
    | cons c cs =>
      cases cs with
      | nil => simp [homogWithTowerNat]
      | cons _ _ => simp at hlen
  | succ m ih =>
    obtain ⟨tk, ts, dk, ds, rfl, rfl, hrest, hdk, htk⟩ := validRevTowersNat_succ hvalid
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hdR
    have hlen_le : 2 ^ m ≤ p.length := by
      rw [hlen, pow_succ]
      omega
    have hlen_take : (p.take (2 ^ m)).length = 2 ^ m := by
      rw [List.length_take, min_eq_left hlen_le]
    have hlen_drop : (p.drop (2 ^ m)).length = 2 ^ m := by
      rw [List.length_drop, hlen, pow_succ]
      omega
    have hdiv : Nat.div (halfOf (m + 1)) 2 = halfOf m := halfOf_succ_div_two m
    have hhalf : halfOf (m + 1) = 2 ^ m := rfl
    simp only [homogWithTowerNat, hdiv, hornerNat_polyAddNat, hornerNat_polyScaleNat,
      hornerNat_polyMulNat]
    rw [hhalf, ih hrest hlen_take, ih hrest hlen_drop, hdk, htk v]
    set u : ℝ := ((a : ℝ) + (b : ℝ) * v) / (d : ℝ)
    have hau : (a : ℝ) + (b : ℝ) * v = (d : ℝ) * u := by
      dsimp [u]
      field_simp [hd_ne]
    have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    rw [hornerNat_take_add_drop hlen_le u, hau, mul_pow]
    calc
      (d : ℝ) ^ (2 ^ m) * ((d : ℝ) ^ (2 ^ m - 1) * hornerNat (p.take (2 ^ m)) u) +
          ((d : ℝ) ^ (2 ^ m - 1) * hornerNat (p.drop (2 ^ m)) u) *
            ((d : ℝ) ^ (2 ^ m) * u ^ (2 ^ m))
        = ((d : ℝ) ^ (2 ^ m) * (d : ℝ) ^ (2 ^ m - 1)) *
            (hornerNat (p.take (2 ^ m)) u + u ^ (2 ^ m) * hornerNat (p.drop (2 ^ m)) u) := by
          ring
      _ = (d : ℝ) ^ (2 ^ (m + 1) - 1) *
            (hornerNat (p.take (2 ^ m)) u + u ^ (2 ^ m) * hornerNat (p.drop (2 ^ m)) u) := by
          rw [← pow_add, hexp]

/-- **Pure-Kernel `List ℕ` Signed-Split Shifted SOS Transfer Theorem**:
If `P = pPos - pNeg` has degree `< 2^m`, its homogenized affine rescalings `(qPos, qNeg)` at
`((a + b v) / d)` satisfy the positive-multiplier inequality
`sosScaleSq * qNeg + scaleK * sosPosVal ≤ sosScaleSq * qPos + scaleK * sosNegVal` coefficientwise,
where `sosPosVal - sosNegVal = (aPos - aNeg)² + v (bPos - bNeg)²`, and `a / d ≤ 2π R²`, then
`(hornerNat pPos (2π ‖x‖₂²) - hornerNat pNeg (2π ‖x‖₂²)) e^{-π ‖x‖₂²} ≥ 0` for all `‖x‖₂ ≥ R`. -/
theorem radialGaussian_nonneg_outside_of_nat_sos
    {pPos pNeg qPos qNeg aPos aNeg bPos bNeg sosPosVal sosNegVal : List ℕ}
    {tsRev : List (List ℕ)} {dsRev : List ℕ}
    {d a b m sosScaleSq scaleK : ℕ} {R : ℝ}
    (hR : 0 ≤ R) (hd : 0 < d) (hb : 0 < b) (hsosScale : 0 < sosScaleSq)
    (hT₀ : (a : ℝ) / (d : ℝ) ≤ 2 * Real.pi * R ^ 2)
    (hlenPos : pPos.length ≤ 2 ^ m) (hlenNeg : pNeg.length ≤ 2 ^ m)
    (htower : validRevTowersNat d a b m tsRev dsRev = true)
    (hqPos : listNatPolyEq
      (homogWithTowerNat tsRev dsRev (halfOf m) (padZerosNat (2 ^ m) pPos)) qPos = true)
    (hqNeg : listNatPolyEq
      (homogWithTowerNat tsRev dsRev (halfOf m) (padZerosNat (2 ^ m) pNeg)) qNeg = true)
    (hsosPos : listNatPolyEq
      (polyAddNat
        (polyAddNat (polyMulNat aPos aPos) (polyMulNat aNeg aNeg))
        (polyShiftXNat (polyAddNat (polyMulNat bPos bPos) (polyMulNat bNeg bNeg))))
      sosPosVal = true)
    (hsosNeg : listNatPolyEq
      (polyAddNat
        (polyScaleNat 2 (polyMulNat aPos aNeg))
        (polyShiftXNat (polyScaleNat 2 (polyMulNat bPos bNeg))))
      sosNegVal = true)
    (hle : listNatLe
      (polyAddNat (polyScaleNat sosScaleSq qNeg) (polyScaleNat scaleK sosPosVal))
      (polyAddNat (polyScaleNat sosScaleSq qPos) (polyScaleNat scaleK sosNegVal)) = true) :
    EventuallyNonnegOutside
      (fun x : Plane =>
        (hornerNat pPos (2 * Real.pi * planarNormSq x) -
          hornerNat pNeg (2 * Real.pi * planarNormSq x)) *
          Real.exp (-Real.pi * planarNormSq x)) R := by
  intro x hx
  have hsq : R ^ 2 ≤ planarNormSq x := sq_le_planarNormSq_of_le_planarNorm hR hx
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have ht : (a : ℝ) / (d : ℝ) ≤ 2 * Real.pi * planarNormSq x :=
    le_trans hT₀ (mul_le_mul_of_nonneg_left hsq hpi)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hsosR : (0 : ℝ) < (sosScaleSq : ℝ) := by exact_mod_cast hsosScale
  set v : ℝ := ((d : ℝ) * (2 * Real.pi * planarNormSq x) - (a : ℝ)) / (b : ℝ)
  have hv : 0 ≤ v := by
    apply div_nonneg _ (le_of_lt hbR)
    have h1 : (a : ℝ) ≤ (d : ℝ) * (2 * Real.pi * planarNormSq x) := by
      have h2 := (div_le_iff₀ hdR).mp ht
      linarith
    linarith
  have htv : 2 * Real.pi * planarNormSq x = ((a : ℝ) + (b : ℝ) * v) / (d : ℝ) := by
    dsimp [v]
    field_simp [ne_of_gt hdR, ne_of_gt hbR]
    ring
  have hqP_eval : hornerNat qPos v =
      (d : ℝ) ^ (2 ^ m - 1) * hornerNat pPos (2 * Real.pi * planarNormSq x) := by
    rw [← hornerNat_eq_of_listNatPolyEq hqPos v,
      hornerNat_homogWithTowerNat hd htower (length_padZerosNat _ _) v,
      hornerNat_padZerosNat hlenPos, ← htv]
  have hqN_eval : hornerNat qNeg v =
      (d : ℝ) ^ (2 ^ m - 1) * hornerNat pNeg (2 * Real.pi * planarNormSq x) := by
    rw [← hornerNat_eq_of_listNatPolyEq hqNeg v,
      hornerNat_homogWithTowerNat hd htower (length_padZerosNat _ _) v,
      hornerNat_padZerosNat hlenNeg, ← htv]
  have hsos_diff : 0 ≤ hornerNat sosPosVal v - hornerNat sosNegVal v := by
    rw [← hornerNat_eq_of_listNatPolyEq hsosPos v, ← hornerNat_eq_of_listNatPolyEq hsosNeg v]
    simp only [hornerNat_polyAddNat, hornerNat_polyShiftXNat, hornerNat_polyScaleNat,
      hornerNat_polyMulNat, Nat.cast_ofNat]
    have hsqA : 0 ≤ (hornerNat aPos v - hornerNat aNeg v) ^ 2 := sq_nonneg _
    have hsqB : 0 ≤ v * (hornerNat bPos v - hornerNat bNeg v) ^ 2 :=
      mul_nonneg hv (sq_nonneg _)
    linarith
  have hdom := hornerNat_le_of_listNatLe hle hv
  simp only [hornerNat_polyAddNat, hornerNat_polyScaleNat] at hdom
  have hk_nonneg : (0 : ℝ) ≤ (scaleK : ℝ) := Nat.cast_nonneg scaleK
  have hk_sos : 0 ≤ (scaleK : ℝ) * (hornerNat sosPosVal v - hornerNat sosNegVal v) :=
    mul_nonneg hk_nonneg hsos_diff
  have hq_diff : 0 ≤ (sosScaleSq : ℝ) * (hornerNat qPos v - hornerNat qNeg v) := by
    linarith
  have hq_nonneg : 0 ≤ hornerNat qPos v - hornerNat qNeg v :=
    nonneg_of_mul_nonneg_right hq_diff hsosR
  rw [hqP_eval, hqN_eval, ← mul_sub] at hq_nonneg
  have hdpow_pos : (0 : ℝ) < (d : ℝ) ^ (2 ^ m - 1) := pow_pos hdR _
  have hp_nonneg :
      0 ≤ hornerNat pPos (2 * Real.pi * planarNormSq x) -
        hornerNat pNeg (2 * Real.pi * planarNormSq x) :=
    nonneg_of_mul_nonneg_right hq_nonneg hdpow_pos
  exact mul_nonneg hp_nonneg (Real.exp_nonneg _)

end TruthMines.Results.PlanarSignUncertainty
