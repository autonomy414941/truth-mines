module

public import TruthMines.Core.NumberTheory.AdelicPlaceCharges
public import TruthMines.Core.NumberTheory.SurfaceSieve.ProjectiveTangent
public import TruthMines.Core.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
public import TruthMines.Core.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.RelativeJacobian
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Kaehler
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Data.Finsupp.Encodable

/-!
# Multi-point sheared block-Jacobian determinants, ultrafield transfer, and product-formula balance

Shared multi-point relative-Jacobian balance machinery underlying Manin upper-exponent bounds
for Fano surfaces (`CubicSurfaces`, `DelPezzoDegreeTwo`):

* **Height-controlled separating slope and cross-product determinants**: `slope`, `cross`,
  `cross_bound`, `slopeLabel`, `slopeLabel_det`, `slope_cross_ne`, `slope_cross_natAbs_le`.
* **Multi-point parameter space `Slot m` and simultaneous generic curve avoidance**:
  `Slot`, `Samples`, `params`, `initial`, `subs`, `subs_eval`, `subs_degree`, `simultaneous`.
* **Block-triangular Kähler determinant and sheared coordinate differences**:
  `groupId`, `blockDet`, `det_blocks`, `linear`, `shear`, `logDer`, `area`, `differentiate`,
  `deriv`, `deriv_apply`, `pd`, `pd_entry`, `pd_shear`, `shear_ne`, `jac_entry`, and the
  mode-polymorphic (`ShearedMode κ m := Option (Fin m → κ)`) block-Jacobian identity
  `modeDeterminant`.
* **Congruent `SieveBatch`, ultrafield limits, and global product-formula balance**:
  `generated`, `basePoints`, `otherPoints`, `generate`, `fin_generated`, `Limit`, `up`,
  `int_height`, `rep_eval`, `SieveBatch`, `few_of_batch_limits`, placewise chart selection
  `select_batch`, and the product-formula contradiction `balance_bound_batch` /
  `contradict_batch_balance`.
-/

@[expose] public noncomputable section

open Finset Filter MvPolynomial Matrix IntermediateField
  Module KaehlerDifferential NumberField
  TruthMines.Core.NumberTheory.AdelicPlaceCharges
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
  TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
  TruthMines.Core.NumberTheory.Vojta.Unbounded
  TruthMines.Core.NumberTheory.Transcendence.Fields
open scoped Classical

namespace TruthMines.Core.NumberTheory.SurfaceSieve

/-! ## Separating slope, cross products, and `slopeLabel` determinants -/

def slope (X K : ℕ) : ℤ := (X : ℤ) ^ (2 * K + 1)

def cross (x y : Point) (i : Fin 4) : ℤ := x i * y 3 - y i * x 3

def slopeLabel (guardPart : Point → ℤ) (X K : ℕ) (x : Point) : Label :=
  ⟨x 0 + slope X K * x 1, x 3, guardPart x⟩

lemma slopeLabel_det (guardPart : Point → ℤ) (X K : ℕ) (x y : Point) :
    (slopeLabel guardPart X K x).det (slopeLabel guardPart X K y) =
      cross x y 0 + slope X K * cross x y 1 := by
  simp only [slopeLabel, Label.det, cross]
  ring

lemma cross_bound {X K : ℕ} {x y : Point}
    (hx : Small (X ^ K) x) (hy : Small (X ^ K) y) (i : Fin 4) :
    (cross x y i).natAbs ≤ 2 * X ^ (2 * K) := by
  rw [cross, two_mul K, pow_add, two_mul]
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (hx _) (hy _)) (Nat.mul_le_mul (hy _) (hx _))

lemma slope_cross_ne {X K : ℕ} (hX : 3 ≤ X) {x y : Point}
    (hx : Small (X ^ K) x) (hy : Small (X ^ K) y)
    (hw : x 3 ≠ 0) (hw' : y 3 ≠ 0) (hne : proj x ≠ proj y) :
    cross x y 0 + slope X K * cross x y 1 ≠ 0 := by
  intro he
  rw [add_eq_zero_iff_eq_neg] at he
  have ha : cross x y 1 = 0 := by
    by_contra hn
    have hl := cross_bound hx hy 0
    rw [he, Int.natAbs_neg, Int.natAbs_mul, slope, Int.natAbs_pow,
      Int.natAbs_natCast, pow_succ'] at hl
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)).trans hl))
      (Nat.mul_lt_mul_of_pos_right hX (by positivity))
  rw [ha, mul_zero, neg_zero] at he
  have hq : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  have hq' : (y 3 : ℚ) ≠ 0 := by exact_mod_cast hw'
  have hh (i : Fin 4) (hc : cross x y i = 0) : frame x ℚ i = frame y ℚ i :=
    (div_eq_div_iff hq hq').mpr (by exact_mod_cast sub_eq_zero.mp hc)
  exact hne (by unfold proj; rw [hh 0 he, hh 1 ha])

lemma slope_cross_natAbs_le {X K : ℕ} (hX : 2 ≤ X) {x y : Point}
    (hx : Small (X ^ K) x) (hy : Small (X ^ K) y) :
    (cross x y 0 + slope X K * cross x y 1).natAbs ≤ X ^ (4 * K + 3) := by
  have hpos : 0 < X := by omega
  have hb (i : Fin 4) := cross_bound hx hy i
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, slope, Int.natAbs_pow, Int.natAbs_natCast]
  have he (i : Fin 4) : (cross x y i).natAbs ≤ X ^ (2 * K + 1) := by
    rw [pow_succ']
    exact (hb i).trans (Nat.mul_le_mul_right _ hX)
  have ht : (cross x y 0).natAbs ≤ X ^ (4 * K + 2) :=
    (he 0).trans (Nat.pow_le_pow_right hpos (by omega))
  rw [pow_succ' X (4 * K + 2)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ hX)
  rw [two_mul (X ^ (4 * K + 2))]
  refine Nat.add_le_add ht ?_
  refine (Nat.mul_le_mul_left _ (he 1)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right hpos (by omega)

/-! ## Multi-point parameter space `Slot m` and simultaneous generic avoidance -/

abbrev Slot (m : ℕ) := Option (Fin m × Fin 2)
abbrev Samples (m : ℕ) := Fin m → Point

def params {m : ℕ} (X K : ℕ) (u : Samples m) : Slot m → ℚ
  | none => (slope X K : ℚ)
  | some (i, j) => proj (u i) j

private def assign {m : ℕ} (a : Slot m → ℚ) (t : ℚ) : Slot m → ℚ
  | none => t
  | some k => a (some k)

private lemma slope_inj (K : ℕ) : Function.Injective (fun X => (slope X K : ℚ)) := by
  intro X Y he
  have he' : X ^ (2 * K + 1) = Y ^ (2 * K + 1) := by
    simp only [slope] at he
    exact_mod_cast he
  exact Nat.pow_left_injective (by omega : 2 * K + 1 ≠ 0) he'

lemma initial {m : ℕ} (K : ℕ) {p : MvPolynomial (Slot m) ℚ} (hp : p ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ∃ a : Slot m → ℚ, a none = (slope X K : ℚ) ∧ eval a p ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a : Slot m → ℚ, eval a p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun z => by rw [map_zero]; exact h z)
  let f : Slot m → Polynomial ℚ := fun i =>
    if i = none then Polynomial.X else Polynomial.C (a i)
  let g := eval₂Hom Polynomial.C f
  have he (t : ℚ) (r : MvPolynomial (Slot m) ℚ) :
      (g r).eval t = eval (assign a t) r := by
    induction r using MvPolynomial.induction_on with
    | C c => simp [g]
    | add r s hr hs => simp [hr, hs]
    | mul_X r i hr =>
      have hi : (g (X i)).eval t = assign a t i := by
        cases i <;> simp [g, f, assign]
      rw [map_mul, Polynomial.eval_mul, hr, hi, map_mul, eval_X]
  have hg : g p ≠ 0 := by
    intro hz
    have hu := he (a none) p
    have ht : assign a (a none) = a := by ext i; cases i <;> rfl
    exact ha (by rw [ht, hz, Polynomial.eval_zero] at hu; exact hu.symm)
  have ht := (slope_inj K).tendsto_cofinite.mono_left atTop_le_cofinite
  filter_upwards [ht.eventually (Polynomial.eventually_eval_ne_zero_cofinite hg)] with X hh
  exact ⟨assign a (slope X K), rfl, by rw [← he]; exact hh⟩

def updateSlot {m : ℕ} (a : Slot m → ℚ) (i : Fin m) (z : Plane) : Slot m → ℚ
  | none => a none
  | some (j, k) => if j = i then z k else a (some (j, k))

def entrySlot {m : ℕ} (a : Slot m → ℚ) (i : Fin m) : Slot m → Curve
  | none => C (a none)
  | some (j, k) => if j = i then X k else C (a (some (j, k)))

def subs {m : ℕ} (a : Slot m → ℚ) (i : Fin m) := bind₁ (entrySlot a i)

lemma subs_eval {m : ℕ} (p : MvPolynomial (Slot m) ℚ) (a : Slot m → ℚ) (i : Fin m)
    (z : Plane) : eval z (subs a i p) = eval (updateSlot a i z) p := by
  rw [← aeval_eq_eval, subs, aeval_bind₁, ← aeval_eq_eval]
  congr 2
  funext j
  match j with
  | none => simp [entrySlot, updateSlot]
  | some (k, l) => by_cases h : k = i <;> simp [entrySlot, updateSlot, h]

lemma subs_degree {m : ℕ} (p : MvPolynomial (Slot m) ℚ) :
    ∃ d : ℕ, ∀ a i, (subs a i p).totalDegree ≤ d := by
  refine ⟨p.totalDegree, fun a i => ?_⟩
  refine (totalDegree_bind₁_le (n := 1) (fun j => ?_) p).trans (by simp)
  match j with
  | none => simp [entrySlot]
  | some (k, l) => by_cases h : k = i <;> simp [entrySlot, h]

lemma simultaneous {m : ℕ} {p : MvPolynomial (Slot m) ℚ} {d X : ℕ} {a : Slot m → ℚ}
    (hd : ∀ a i, (subs a i p).totalDegree ≤ d) (ha : eval a p ≠ 0)
    {s : Finset Point} (hs : 0 < #s) (hsp : Sparse proj d s X) (hX : d < X)
    (r : Finset (Fin m)) :
    ∃ b : Slot m → ℚ, b none = a none ∧ eval b p ≠ 0 ∧
      ∀ i ∈ r, ∃ x ∈ s, ∀ j, b (some (i, j)) = proj x j := by
  induction r using Finset.induction_on with
  | empty => exact ⟨a, rfl, ha, by simp⟩
  | @insert i r hi ih =>
    obtain ⟨b, hb, hb', hs'⟩ := ih
    have hg : subs b i p ≠ 0 := by
      intro he
      let z := fun j => b (some (i, j))
      have hu : updateSlot b i z = b := by
        funext q
        match q with
        | none => rfl
        | some (j, k) => by_cases h : j = i <;> simp [updateSlot, z, h]
      have h := subs_eval p b i z
      rw [hu, he, map_zero] at h
      exact hb' h.symm
    obtain ⟨x, hx, he⟩ := hsp.avoid hX hs _ hg (hd b i)
    rw [subs_eval] at he
    refine ⟨updateSlot b i (proj x), hb, he, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hr
    · exact ⟨x, hx, fun _ => by simp [updateSlot]⟩
    have hn : j ≠ i := fun e => hi (e ▸ hr)
    obtain ⟨y, hy, hy'⟩ := hs' j hr
    exact ⟨y, hy, fun k => by simp [updateSlot, hn, hy']⟩

/-! ## Block-triangular matrices on `Slot m` -/

def groupId {m : ℕ} : Slot m → WithBot (Fin m)
  | none => ⊥
  | some (i, _) => i

private def firstBlock {m : ℕ} : Unit ≃ {a : Slot m // groupId a = ⊥} where
  toFun _ := ⟨none, rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨_ | ⟨i, j⟩, h⟩
    · rfl
    · simp [groupId] at h

private def nextBlock {m : ℕ} (i : Fin m) : Fin 2 ≃ {a : Slot m // groupId a = ↑i} where
  toFun j := ⟨some (i, j), rfl⟩
  invFun a := a.val.elim 0 Prod.snd
  left_inv _ := rfl
  right_inv a := by
    rcases a with ⟨_ | ⟨k, j⟩, h⟩
    · simp [groupId] at h
    · simp [groupId] at h
      subst k
      rfl

def blockDet {L : Type} [Field L] {m : ℕ} (A : Matrix (Slot m) (Slot m) L) (i : Fin m) : L :=
  A (some (i, 0)) (some (i, 0)) * A (some (i, 1)) (some (i, 1)) -
    A (some (i, 0)) (some (i, 1)) * A (some (i, 1)) (some (i, 0))

private lemma det_first {L : Type} [Field L] {m : ℕ} (A : Matrix (Slot m) (Slot m) L) :
    (A.toSquareBlock groupId ⊥).det = A none none := by
  rw [← det_submatrix_equiv_self firstBlock, det_unique]
  rfl

private lemma det_next {L : Type} [Field L] {m : ℕ} (A : Matrix (Slot m) (Slot m) L)
    (i : Fin m) : (A.toSquareBlock groupId ↑i).det = blockDet A i := by
  rw [← det_submatrix_equiv_self (nextBlock i), det_fin_two]
  rfl

private abbrev allBlocks (m : ℕ) : Fintype (WithBot (Fin m)) :=
  inferInstanceAs (Fintype (Option (Fin m)))

private lemma prod_bot {L : Type} [Field L] {m : ℕ} (f : WithBot (Fin m) → L) :
    let _ := allBlocks m
    (∏ i, f i) = f ⊥ * ∏ i : Fin m, f ↑i :=
  Fintype.prod_option (fun i : Option (Fin m) => f i)

private lemma blocks_prod {L : Type} [Field L] {m : ℕ} (A : Matrix (Slot m) (Slot m) L) :
    let _ := allBlocks m
    (∏ k : WithBot (Fin m), (A.toSquareBlock groupId k).det) =
      A none none * ∏ i, blockDet A i := by
  intro
  rw [prod_bot (fun i => (A.toSquareBlock groupId i).det)]
  exact congrArg₂ (· * ·) (det_first A) (prod_congr rfl fun i _ => det_next A i)

theorem det_blocks {L : Type} [Field L] {m : ℕ} {A : Matrix (Slot m) (Slot m) L}
    (h₁ : ∀ i j, A (some (i, j)) none = 0)
    (h₂ : ∀ i j k l, k < i → A (some (i, j)) (some (k, l)) = 0) :
    A.det = A none none * ∏ i, blockDet A i := by
  have hh : A.BlockTriangular groupId := by
    rintro (_ | ⟨i, j⟩) (_ | ⟨k, l⟩) h
    · exact (lt_irrefl _ h).elim
    · exact (not_lt_of_ge (bot_le : (⊥ : WithBot (Fin m)) ≤ (k : WithBot (Fin m))) h).elim
    · exact h₁ i j
    · exact h₂ i j k l (WithBot.coe_lt_coe.mp h)
  let _ := allBlocks m
  have he : (univ : Finset (Slot m)).image groupId = univ := by
    refine eq_univ_iff_forall.mpr ?_
    intro k
    induction k using WithBot.recBotCoe with
    | bot => exact mem_image.mpr ⟨none, mem_univ _, rfl⟩
    | coe i => exact mem_image.mpr ⟨some (i, 0), mem_univ _, rfl⟩
  rw [Matrix.BlockTriangular.det (b := groupId (m := m)) hh, he]
  exact blocks_prod A

/-! ## Logarithmic derivations, Kähler basis coordinates, and sheared block-Jacobians -/

def linear {L : Type} [Field L] {m : ℕ} (z : Slot m → L) (i : Fin m) : L :=
  z (some (i, 0)) + z none * z (some (i, 1))

def shear {L : Type} [Field L] {m : ℕ} [NeZero m] (z : Slot m → L) (i : Fin m) : L :=
  if i = 0 then z (some (i, 0)) else linear z i - linear z 0

def logDer {L : Type} [Field L] [CharZero L] (δ : Derivation ℚ L L) (x : L) : L :=
  x⁻¹ * δ x

def area {L : Type} [Field L] [CharZero L] (D₀ D₁ : Derivation ℚ L L) (f : Fin 2 → L) : L :=
  logDer D₀ (f 0) * logDer D₁ (f 1) - logDer D₀ (f 1) * logDer D₁ (f 0)

lemma differentiate {L : Type} [Field L] [CharZero L] (δ : Derivation ℚ L L)
    (u : Vec L) (F : Form) :
    δ (value F u) = ∑ j, δ (u j) * value (pderiv j F) u := by
  unfold value
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, map_mul, Derivation.leibniz, hp, map_X, eval_X]
    simp only [pderiv_mul, map_add, map_mul, mul_add, sum_add_distrib, map_X, eval_X,
      smul_eq_mul, mul_sum]
    conv_lhs => rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact sum_congr rfl fun j _ => by ring
    · rw [sum_eq_single k]
      · simp [mul_comm]
      · intro j _ hj
        simp [pderiv_X, Ne.symm hj]
      · simp

def deriv {L : Type} [Field L] [CharZero L] {m : ℕ}
    (b : Basis (Slot m) L Ω[L⁄ℚ]) (k : Slot m) : Derivation ℚ L L :=
  (b.coord k).compDer (D ℚ L)

lemma deriv_apply {L : Type} [Field L] [CharZero L] {m : ℕ} {z : Slot m → L}
    (h : IsTranscendenceBasis ℚ z) (k j : Slot m) :
    deriv (kaehlerBasis h) k (z j) = if j = k then 1 else 0 := by
  change (kaehlerBasis h).repr (D ℚ L (z j)) k = _
  rw [← kaehlerBasis_apply h, Basis.repr_self_apply]

def pd {L : Type} [Field L] [CharZero L] {m : ℕ} {z : Slot m → L}
    (b : IsTranscendenceBasis ℚ z) (i : Fin m) (k : Fin 2) : Derivation ℚ L L :=
  deriv (kaehlerBasis b) (some (i, k))

lemma pd_entry {L : Type} [Field L] [CharZero L] {m : ℕ} {z : Slot m → L}
    (h : IsTranscendenceBasis ℚ z) (i : Fin m) (k : Fin 2) (j : Slot m) :
    pd h i k (z j) = if j = some (i, k) then 1 else 0 :=
  deriv_apply h _ _

lemma pd_shear {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m] {z : Slot m → L}
    (h : IsTranscendenceBasis ℚ z) (i : Fin m) :
    pd h i 0 (shear z i) = 1 := by
  by_cases hi : i = 0
  · simp [shear, hi, pd_entry]
  simp [shear, hi, linear, map_sub, map_add, Derivation.leibniz, pd_entry, Ne.symm hi]

lemma shear_ne {L : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m] {z : Slot m → L}
    (h : IsTranscendenceBasis ℚ z) (i : Fin m) :
    shear z i ≠ 0 := by
  intro he
  have hh := pd_shear h i
  rw [he, map_zero] at hh
  exact zero_ne_one hh

lemma jac_entry {L : Type} [Field L] [CharZero L] {m : ℕ}
    (b : Basis (Slot m) L Ω[L⁄ℚ]) (f : Slot m → L) (i j : Slot m) :
    b.toMatrix (fun j => dlog ℚ (f j)) i j = logDer (deriv b i) (f j) := by
  rw [Basis.toMatrix_apply, dlog, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rfl

/-- Mode family indexed by `none` (the common congruence-sheared coordinate chart) or
`some k` (an ordinary local chart `k i : κ` chosen independently for each point `i`). -/
abbrev ShearedMode (κ : Type) (m : ℕ) := Option (Fin m → κ)

def modePair {L κ : Type} [Field L] {m : ℕ} [NeZero m]
    (ordPair : Fin m → κ → Fin 2 → L) (z : Slot m → L) (i : Fin m) :
    ShearedMode κ m → Fin 2 → L
  | none => ![shear z i, z (some (i, 1))]
  | some k => ordPair i (k i)

def modeLocalJac {L κ : Type} [Field L] {m : ℕ} [NeZero m]
    (ordJac : Fin m → κ → L) (resDenom : Fin m → L) (z : Slot m → L) (i : Fin m) :
    ShearedMode κ m → L
  | none => resDenom i / (shear z i * z (some (i, 1)))
  | some k => ordJac i (k i)

def modeFunctions {L κ : Type} [Field L] {m : ℕ} [NeZero m]
    (ordPair : Fin m → κ → Fin 2 → L) (z : Slot m → L) (a : ShearedMode κ m) :
    Slot m → L
  | none => z none
  | some (i, j) => modePair ordPair z i a j

def modeJac {L κ : Type} [Field L] {m : ℕ} [NeZero m]
    (ordJac : Fin m → κ → L) (resDenom : Fin m → L) (z : Slot m → L)
    (a : ShearedMode κ m) : L :=
  (z none)⁻¹ * ∏ i : Fin m, modeLocalJac ordJac resDenom z i a / resDenom i

def modeValid {κ : Type} {m : ℕ} (ordValid : Fin m → κ → Prop) :
    ShearedMode κ m → Prop
  | none => True
  | some k => ∀ i : Fin m, ordValid i (k i)

lemma modeFunctions_ne {L κ : Type} [Field L] {m : ℕ} [NeZero m]
    {ordPair : Fin m → κ → Fin 2 → L} {z : Slot m → L}
    (hz : ∀ j : Slot m, z j ≠ 0) (hs : ∀ i : Fin m, shear z i ≠ 0)
    (hord : ∀ (i : Fin m) (k : κ) (j : Fin 2), ordPair i k j ≠ 0)
    (a : ShearedMode κ m) (j : Slot m) :
    modeFunctions ordPair z a j ≠ 0 := by
  rcases j with _ | ⟨i, j⟩
  · exact hz none
  cases a with
  | none =>
    fin_cases j
    · exact hs i
    · exact hz (some (i, 1))
  | some k => exact hord i (k i) j

lemma modeLocalJac_ne {L κ : Type} [Field L] {m : ℕ} [NeZero m]
    {ordJac : Fin m → κ → L} {resDenom : Fin m → L} {z : Slot m → L}
    {ordValid : Fin m → κ → Prop}
    (hz : ∀ j : Slot m, z j ≠ 0) (hs : ∀ i : Fin m, shear z i ≠ 0)
    (hres : ∀ i : Fin m, resDenom i ≠ 0)
    (hjac : ∀ (i : Fin m) (k : κ), ordValid i k → ordJac i k ≠ 0)
    {a : ShearedMode κ m} (ha : modeValid ordValid a) (i : Fin m) :
    modeLocalJac ordJac resDenom z i a ≠ 0 := by
  cases a with
  | none => exact div_ne_zero (hres i) (mul_ne_zero (hs i) (hz (some (i, 1))))
  | some k => exact hjac i (k i) (ha i)

lemma modeAvailable {L κ : Type} [Field L] {m : ℕ} [NeZero m]
    {ordPair : Fin m → κ → Fin 2 → L} {ordJac : Fin m → κ → L}
    {resDenom : Fin m → L} {z : Slot m → L} {ordValid : Fin m → κ → Prop}
    (hz : ∀ j : Slot m, z j ≠ 0) (hs : ∀ i : Fin m, shear z i ≠ 0)
    (hres : ∀ i : Fin m, resDenom i ≠ 0)
    (hord : ∀ (i : Fin m) (k : κ) (j : Fin 2), ordPair i k j ≠ 0)
    (hjac : ∀ (i : Fin m) (k : κ), ordValid i k → ordJac i k ≠ 0)
    {a : ShearedMode κ m} (ha : modeValid ordValid a) :
    (∀ j : Slot m, modeFunctions ordPair z a j ≠ 0) ∧
      modeJac ordJac resDenom z a ≠ 0 := by
  refine ⟨modeFunctions_ne hz hs hord a,
    mul_ne_zero (inv_ne_zero (hz none)) (prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (modeLocalJac_ne hz hs hres hjac ha i) (hres i))⟩

theorem modeDeterminant {L κ : Type} [Field L] [CharZero L] {m : ℕ} [NeZero m]
    {z : Slot m → L} (hb : IsTranscendenceBasis ℚ z)
    (ordPair : Fin m → κ → Fin 2 → L) (ordJac : Fin m → κ → L)
    (resDenom : Fin m → L) (hres : ∀ i : Fin m, resDenom i ≠ 0)
    (harea : ∀ (i : Fin m) (k : κ),
      area (pd hb i 0) (pd hb i 1) (ordPair i k) = ordJac i k / resDenom i)
    (hoff : ∀ (i k : Fin m), k < i → ∀ (j r : Fin 2) (l : κ),
      logDer (pd hb i j) (ordPair k l r) = 0)
    (a : ShearedMode κ m) :
    modeJac ordJac resDenom z a =
      (kaehlerBasis hb).det (fun j => dlog ℚ (modeFunctions ordPair z a j)) := by
  symm
  let b := kaehlerBasis hb
  let A := b.toMatrix (fun j => dlog ℚ (modeFunctions ordPair z a j))
  change A.det = _
  have h₁ (i : Fin m) (j : Fin 2) : A (some (i, j)) none = 0 := by
    rw [show A (some (i, j)) none = _ from jac_entry _ _ _ _, modeFunctions, logDer]
    simp [b, deriv_apply]
  have h₂ (i : Fin m) (j : Fin 2) (k : Fin m) (r : Fin 2) (hlt : k < i) :
      A (some (i, j)) (some (k, r)) = 0 := by
    dsimp [A]
    rw [jac_entry]
    change logDer (pd hb i j) (modePair ordPair z k a r) = 0
    have hk := hlt.ne
    have hi : 0 ≠ i := (Fin.zero_le k).trans_lt hlt |>.ne
    cases a with
    | none =>
      by_cases hz : k = 0 <;> fin_cases r <;>
        simp [modePair, logDer, shear, hz, linear, Derivation.leibniz, pd_entry, hk, hi]
    | some f =>
      exact hoff i k hlt j r (f k)
  rw [det_blocks h₁ h₂, modeJac]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i _ => ?_)
  · dsimp [A]
    rw [jac_entry, modeFunctions, logDer]
    simp [b, deriv_apply]
  · unfold blockDet
    dsimp [A]
    simp only [jac_entry]
    change area (pd hb i 0) (pd hb i 1) (modePair ordPair z i a) = _
    cases a with
    | none =>
      simp [modePair, area, logDer, pd_shear, pd_entry, modeLocalJac]
      have := hres i
      field_simp
    | some f =>
      exact harea i (f i)

/-! ## Generated function fields, ultrafield limits, and `SieveBatch` balance -/

def generated {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c : Fin m → L) : IntermediateField ℚ L :=
  adjoin ℚ (Set.range z ∪ Set.range c)

def basePoints {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c : Fin m → L) (j : Slot m) : generated z c :=
  ⟨z j, subset_adjoin _ _ (Or.inl (Set.mem_range_self _))⟩

def otherPoints {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c : Fin m → L) (i : Fin m) : generated z c :=
  ⟨c i, subset_adjoin _ _ (Or.inr (Set.mem_range_self _))⟩

lemma generate {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c : Fin m → L) :
    generated (basePoints z c) (otherPoints z c) = ⊤ := by
  let E := generated z c
  apply IntermediateField.map_injective E.val
  erw [generated, IntermediateField.adjoin_map, Set.image_union,
    ← Set.range_comp, ← Set.range_comp]
  change E = IntermediateField.map E.val ⊤
  ext x
  rw [IntermediateField.mem_map]
  exact ⟨fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩, fun ⟨y, _, e⟩ => e ▸ y.property⟩

lemma fin_generated {L : Type} [Field L] [CharZero L] {m : ℕ}
    (z : Slot m → L) (c : Fin m → L) : Algebra.EssFiniteType ℚ (generated z c) :=
  IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite
    ((Set.finite_range z).union (Set.finite_range c)))

abbrev Limit {ι : Type} (u : Ultrafilter ι) := Ultrafield u (fun _ => ℚ)

abbrev up {ι : Type} (u : Ultrafilter ι) : (ι → ℚ) →+* Limit u := Ultrafield.mk

lemma through_mul {ι : Type} {u : Ultrafilter ι} (a b : ι → ℚ) :
    up u (fun i => a i * b i) = up u a * up u b :=
  map_mul (up u) a b

lemma through_neg {ι : Type} {u : Ultrafilter ι} (a : ι → ℚ) :
    up u (fun i => -a i) = -up u a :=
  map_neg (up u) a

lemma through_inv {ι : Type} {u : Ultrafilter ι} (a : ι → ℚ) :
    up u (fun i => (a i)⁻¹) = (up u a)⁻¹ :=
  Ultrafield.mk_inv _

lemma through_prod {ι α : Type} [Fintype α] {u : Ultrafilter ι} (a : ι → α → ℚ) :
    up u (fun i => ∏ j, a i j) = ∏ j, up u (fun i => a i j) := by
  rw [← map_prod]
  exact congrArg (up u) (funext fun i => by simp)

lemma int_height {z : ℤ} {X d : ℕ} (hX : 1 ≤ X) (hz : z.natAbs ≤ X ^ d) :
    height (z : ℚ) ≤ d * Real.log X := by
  rw [height_eq, Module.finrank_self, Nat.cast_one, div_one]
  by_cases hn : z = 0
  · rw [hn, Int.cast_zero, Height.logHeight₁_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hX))
  have : NeZero z.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  have he : Height.logHeight₁ (z : ℚ) = Height.logHeight₁ (z.natAbs : ℚ) := by
    rcases le_total 0 z with h | h
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
    · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h,
        Int.cast_neg, Height.logHeight₁_neg]
  rw [he, Rat.logHeight₁_natCast, ← Real.log_pow, ← Nat.cast_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hz)

lemma rep_eval {ι L : Type} [Field L] {u : Ultrafilter ι} (φ : L →+* Limit u) :
    ArithmeticJacobian.IsEval (F := fun _ => ℚ) u (fun a => (φ a).rep) := by
  constructor
  · exact Ultrafield.mk_eq_zero.mp (by rw [Ultrafield.mk_rep, map_zero])
  · apply Ultrafield.mk_eq_mk.mp
    rw [Ultrafield.mk_rep, map_one]
    exact (map_one (up u)).symm
  · intro a b
    apply Ultrafield.mk_eq_mk.mp
    rw [Ultrafield.mk_rep, map_add]
    exact ((map_add (up u) (φ a).rep (φ b).rep).trans (by simp [up])).symm
  · intro a b
    apply Ultrafield.mk_eq_mk.mp
    rw [Ultrafield.mk_rep, map_mul]
    exact ((map_mul (up u) (φ a).rep (φ b).rep).trans (by simp [up])).symm

/-- A congruent `m`-tuple of chart points sharing `n` good separating primes in
`(size^l, size^(l + 1)]`. -/
structure SieveBatch (chartPred : ℕ → Point → Prop) (guardPart : Point → ℤ)
    (m K l n : ℕ) where
  size : ℕ
  pts : Samples m
  primes : Finset ℕ
  pos : 3 ≤ size
  chart : ∀ i : Fin m, chartPred (size ^ K) (pts i)
  card : #primes = n
  good : ∀ p ∈ primes, p.Prime ∧ size ^ l < p ∧ p ≤ size ^ (l + 1) ∧
    ∀ i : Fin m, ¬ (p : ℤ) ∣ (slopeLabel guardPart size K (pts i)).guard ∧
      ∀ j : Fin m, (p : ℤ) ∣
        (slopeLabel guardPart size K (pts i)).det (slopeLabel guardPart size K (pts j))

namespace SieveBatch

open Real

variable {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ} {m K l n : ℕ}

def coord (w : SieveBatch chartPred guardPart m K l n) : Slot m → ℚ :=
  params w.size K w.pts

def modulus (w : SieveBatch chartPred guardPart m K l n) : ℕ :=
  ∏ p ∈ w.primes, p

def parameter (w : SieveBatch chartPred guardPart m K l n) : ℕ :=
  w.size ^ (2 * K + 1)

lemma parameter_eq (w : SieveBatch chartPred guardPart m K l n) :
    w.coord none = (w.parameter : ℚ) := by
  simp [coord, params, slope, parameter]

lemma parameter_pos (w : SieveBatch chartPred guardPart m K l n) :
    0 < w.parameter :=
  pow_pos (lt_of_lt_of_le (by decide) w.pos) _

lemma modulus_pos (w : SieveBatch chartPred guardPart m K l n) :
    0 < w.modulus :=
  prod_pos fun p hp => (w.good p hp).1.pos

lemma log_modulus (w : SieveBatch chartPred guardPart m K l n) :
    (n : ℝ) * l * log w.size ≤ log w.modulus := by
  have hp : 0 < w.size := lt_of_lt_of_le (by decide) w.pos
  have he : (w.size ^ l) ^ n ≤ w.modulus := by
    calc
      (w.size ^ l) ^ n = ∏ _p ∈ w.primes, w.size ^ l := by rw [prod_const, w.card]
      _ ≤ w.modulus := prod_le_prod fun p h => (w.good p h).2.1.le
  have hh := log_le_log (show (0 : ℝ) < ((w.size ^ l) ^ n : ℕ) by positivity)
    (Nat.cast_le.mpr he)
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, ← mul_assoc] at hh
  exact hh

lemma coprime (w : SieveBatch chartPred guardPart m K l n) (i : Fin m) :
    IsCoprime (w.modulus : ℤ) ((w.pts i 3) * guardPart (w.pts i)) := by
  rw [modulus, Nat.cast_prod]
  exact IsCoprime.prod_left fun p hp =>
    (Nat.prime_iff_prime_int.mp (w.good p hp).1).coprime_iff_not_dvd.mpr
      ((w.good p hp).2.2.2 i).1

lemma divides (w : SieveBatch chartPred guardPart m K l n) (i j : Fin m) :
    (w.modulus : ℤ) ∣
      (slopeLabel guardPart w.size K (w.pts i)).det
        (slopeLabel guardPart w.size K (w.pts j)) := by
  rw [modulus, Nat.cast_prod]
  apply prod_dvd_of_coprime _ (fun p hp => ((w.good p hp).2.2.2 i).2 j)
  exact fun p hp q hq hne => (Nat.coprime_primes (w.good p hp).1
    (w.good q hq).1 |>.mpr hne).isCoprime

lemma units (w : SieveBatch chartPred guardPart m K l n) (v : FinPlace ℚ)
    (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (w.pts i 3) = 1 ∧ v.abv (guardPart (w.pts i)) = 1 :=
  ⟨unit_coprime v (w.coprime i).of_mul_right_left hv,
    unit_coprime v (w.coprime i).of_mul_right_right hv⟩

lemma proj_bound (w : SieveBatch chartPred guardPart m K l n) (v : FinPlace ℚ)
    (hv : v.abv w.modulus ≠ 1) (i : Fin m) (j : Fin 2) :
    v.abv (w.coord (some (i, j))) ≤ 1 := by
  fin_cases j <;> simp [coord, params, proj, frame, (w.units v hv i).1, int_le v]

lemma shear_eq [NeZero m] (w : SieveBatch chartPred guardPart m K l n)
    (hlast : ∀ i : Fin m, w.pts i 3 ≠ 0) {i : Fin m} (hi : i ≠ 0) :
    shear w.coord i =
      ((slopeLabel guardPart w.size K (w.pts i)).det
        (slopeLabel guardPart w.size K (w.pts 0)) : ℚ) /
        ((w.pts i 3 : ℚ) * (w.pts 0 3 : ℚ)) := by
  have h₁ : (w.pts i 3 : ℚ) ≠ 0 := by exact_mod_cast hlast i
  have h₂ : (w.pts 0 3 : ℚ) ≠ 0 := by exact_mod_cast hlast 0
  simp [shear, hi, linear, coord, params, proj, slopeLabel_det, cross, frame]
  field_simp
  ring

lemma shear_bound [NeZero m] (w : SieveBatch chartPred guardPart m K l n)
    (hlast : ∀ i : Fin m, w.pts i 3 ≠ 0) (v : FinPlace ℚ)
    (hv : v.abv w.modulus ≠ 1) (i : Fin m) :
    v.abv (shear w.coord i) ≤ if i = 0 then 1 else v.abv w.modulus := by
  split_ifs with hi
  · simp only [shear, hi, ite_true]
    exact w.proj_bound v hv 0 0
  · rw [w.shear_eq hlast hi, map_div₀, map_mul, (w.units v hv i).1,
      (w.units v hv 0).1, one_mul, div_one]
    obtain ⟨z, hz⟩ := w.divides i 0
    rw [hz, Int.cast_mul, Int.cast_natCast, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) (int_le v z)

lemma parameter_cost (w : SieveBatch chartPred guardPart m K l n) (v : Place ℚ) :
    0 ≤ contribution w.parameter v ∧
      (v.abv (w.coord none) ≠ 1 → step v ≤ contribution w.parameter v) := by
  rw [w.parameter_eq]
  cases v with
  | inf w' =>
    rw [contribution_inf]
    exact ⟨le_rfl, fun _ => le_rfl⟩
  | fin w' =>
    change 0 ≤ contribution w.parameter w'.place ∧
      (_ → step w'.place ≤ contribution w.parameter w'.place)
    rw [contribution_fin]
    exact ⟨ord_nat w' _, step_le_ord w' w.parameter_pos⟩

lemma function_cost {κ : Type} [NeZero m] (w : SieveBatch chartPred guardPart m K l n)
    (ordPair : Fin m → κ → Fin 2 → ℚ) (v : Place ℚ) (a : ShearedMode κ m) :
    penalty v (modeFunctions ordPair w.coord a) ≤
      contribution w.parameter v + ∑ i : Fin m, penalty v (modePair ordPair w.coord i a) := by
  have hp := w.parameter_cost v
  have hn (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :=
    penalty_nonneg v (modePair ordPair w.coord i a)
  unfold penalty
  split
  · exact add_nonneg hp.1 (sum_nonneg hn)
  next h =>
    push Not at h
    obtain ⟨_ | ⟨i, j⟩, hj⟩ := h
    · exact (hp.2 hj).trans (le_add_of_nonneg_right (sum_nonneg hn))
    refine le_trans ?_ ((single_le_sum hn (mem_univ i)).trans (le_add_of_nonneg_left hp.1))
    have hh : ¬ ∀ j, v.abv (modePair ordPair w.coord i a j) = 1 := fun h => hj (h j)
    simp [penalty, hh]

lemma special_sum {κ : Type} [NeZero m] (w : SieveBatch chartPred guardPart m K l n)
    (hlast : ∀ i : Fin m, w.pts i 3 ≠ 0)
    (hcoord_ne : ∀ j : Slot m, w.coord j ≠ 0)
    (hshear_ne : ∀ i : Fin m, shear w.coord i ≠ 0)
    (ordPair : Fin m → κ → Fin 2 → ℚ) (ordJac : Fin m → κ → ℚ)
    (resDenom : Fin m → ℚ)
    (v : FinPlace ℚ) (hv : v.abv w.modulus ≠ 1)
    (hres_unit : ∀ i : Fin m, v.abv (resDenom i) = 1) :
    ((m : ℝ) - 2) * ord v.place w.modulus +
      penalty v.place (modeFunctions ordPair w.coord none) ≤
        ∑ i : Fin m, log (v.abv (modeLocalJac ordJac resDenom w.coord i none)) := by
  have hterm (i : Fin m) :
      (if i = 0 then (0 : ℝ) else ord v.place w.modulus) ≤
        log (v.abv (modeLocalJac ordJac resDenom w.coord i none)) := by
    have hp := v.abv.pos (mul_ne_zero (hshear_ne i) (hcoord_ne (some (i, 1))))
    have hb : v.abv (shear w.coord i * w.coord (some (i, 1))) ≤
        if i = 0 then 1 else v.abv w.modulus := by
      rw [map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (w.proj_bound v hv i 1)).trans
        (w.shear_bound hlast v hv i)
    rw [modeLocalJac, map_div₀, hres_unit i, one_div, log_inv]
    refine le_trans ?_ (neg_le_neg (log_le_log hp hb))
    split <;> simp [ord, FinPlace.place]
  have hp := (penalty_le v.place (modeFunctions ordPair w.coord none)).trans
    (step_le_ord v w.modulus_pos hv)
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => hterm i)
  have he (i : Fin m) : (if i = 0 then (0 : ℝ) else ord v.place w.modulus) =
      ord v.place w.modulus - if i = 0 then ord v.place w.modulus else 0 := by
    split <;> simp
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true]
  linarith

end SieveBatch

def batchCoordinates {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ}
    {m K l n : ℕ} {ι : Type} (u : Ultrafilter ι)
    (w : ι → SieveBatch chartPred guardPart m K l n) (j : Slot m) : Limit u :=
  up u fun i => (w i).coord j

lemma eval_up_batch {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ}
    {m K l n : ℕ} {ι : Type} (u : Ultrafilter ι)
    (w : ι → SieveBatch chartPred guardPart m K l n) (p : MvPolynomial (Slot m) ℚ) :
    aeval (batchCoordinates u w) p = up u (fun i => eval (w i).coord p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, eval_C]
    exact ((up u).toRatAlgHom.commutes a).symm
  | add p r hp hr =>
    rw [map_add, hp, hr, ← map_add]
    exact congrArg (up u) (funext fun i => (map_add _ _ _).symm)
  | mul_X p j hp =>
    rw [map_mul, hp, aeval_X, batchCoordinates, ← map_mul]
    exact congrArg (up u) (funext fun i => by simp)

theorem few_of_batch_limits {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ}
    {m K l n : ℕ} {FewProp : Prop}
    (hextract : ∀ d : ℕ, ¬ FewProp → ∃ᶠ X : ℕ in atTop,
      ∃ (v : Finset Point) (t : Finset ℕ), (∀ x ∈ v, chartPred (X ^ K) x) ∧
        0 < #v ∧ Sparse proj d v X ∧ #t = n ∧ Close X l (slopeLabel guardPart X K) v t)
    (lim : ∀ {ι : Type} (u : Ultrafilter ι) (w : ι → SieveBatch chartPred guardPart m K l n),
      Tendsto (fun i => (w i).size) u atTop →
      AlgebraicIndependent ℚ (batchCoordinates u w) → False) :
    FewProp := by
  by_contra hn
  have htuple : ∀ (b : ℕ) {p : MvPolynomial (Slot m) ℚ}, p ≠ 0 →
      ∃ w : SieveBatch chartPred guardPart m K l n, b ≤ w.size ∧ eval w.coord p ≠ 0 := by
    intro b p hp
    obtain ⟨d, hd⟩ := subs_degree p
    have he := (hextract d hn).and_eventually ((initial K hp).and
      ((eventually_ge_atTop b).and ((eventually_gt_atTop d).and (eventually_ge_atTop 3))))
    obtain ⟨X, h₁, ⟨a, ha, ha'⟩, hb, hX', hpos⟩ := he.exists
    obtain ⟨v, t, hv, hv', hsp, ht, hclose⟩ := h₁
    obtain ⟨c, hc_eq, hc', hz⟩ := simultaneous hd ha' hv' hsp hX' univ
    choose u hu hu' using fun i => hz i (mem_univ i)
    let w : SieveBatch chartPred guardPart m K l n :=
      ⟨X, u, t, hpos, fun i => hv _ (hu i), ht, by
        intro q hq
        obtain ⟨hq₁, hq₂, hq₃, he_q⟩ := hclose q hq
        exact ⟨hq₁, hq₂, hq₃, fun i =>
          ⟨(he_q _ (hu i)).1, fun j => (he_q _ (hu i)).2 _ (hu j)⟩⟩⟩
    have hw : w.coord = c := by
      funext j
      match j with
      | none => exact (hc_eq.trans ha).symm
      | some (i, k) => exact (hu' i k).symm
    exact ⟨w, hb, hw.symm ▸ hc'⟩
  let ρ := {p : MvPolynomial (Slot m) ℚ // p ≠ 0}
  let κ := ℕ × Finset ρ
  let u : Ultrafilter κ := Ultrafilter.of atTop
  have ge (a : κ) : ∀ᶠ i in u, a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let g (i : κ) := ∏ p ∈ i.2, p.val
  have hg (i : κ) : g i ≠ 0 := prod_ne_zero_iff.mpr fun p _ => p.property
  choose w hw hw' using fun i : κ => htuple i.1 (hg i)
  apply lim u w
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [ge (k, ∅)] with i hi
    exact hi.1.trans (hw i)
  refine algebraicIndependent_iff.mpr fun p hz => ?_
  by_contra hp
  rw [eval_up_batch, up, Ultrafield.mk_eq_zero] at hz
  let r : ρ := ⟨p, hp⟩
  obtain ⟨i, hi, hpi⟩ := ((ge (0, {r})).and hz).exists
  apply hw' i
  rw [show g i = ∏ q ∈ i.2, q.val from rfl, map_prod]
  exact prod_eq_zero (hi.2 (mem_singleton_self r)) hpi

lemma cheap_batch {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ}
    {m K l n : ℕ} {ι : Type} {u : Ultrafilter ι}
    {w : ι → SieveBatch chartPred guardPart m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop)
    (hbase : ∀ (i : ι) (j : Fin m),
      ((w i).pts j 0).natAbs ≤ (w i).size ^ K ∧
      ((w i).pts j 1).natAbs ≤ (w i).size ^ K ∧
      ((w i).pts j 3).natAbs ≤ (w i).size ^ K)
    {extCoord : ι → Fin m → ℚ} {dExt extDenPow : ℕ}
    (hext : ∀ (i : ι) (j : Fin m), ∃ num : ℤ,
      extCoord i j = (num : ℚ) / ((w i).pts j 3 : ℚ) ^ extDenPow ∧
      num.natAbs ≤ (w i).size ^ dExt) :
    ∀ a : generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j),
      ∃ C, ∀ᶠ i in u, height (a.val.rep i) ≤ C * Real.log (w i).size := by
  let sc (i : ι) : ℝ := Real.log (w i).size
  have hsc : Tendsto sc u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  let S : Subfield (Limit u) := Ultrafield.bddHeight hsc
  let T : IntermediateField ℚ (Limit u) := S.toIntermediateField (fun q => by simp)
  have he {d : ℕ} (z : ι → ℤ) (hz : ∀ i, (z i).natAbs ≤ (w i).size ^ d) :
      up u (fun i => (z i : ℚ)) ∈ S := by
    apply Ultrafield.mk_mem_bddHeight.mpr
    exact ⟨d, .of_forall fun i => int_height (le_trans (by decide) (w i).pos) (hz i)⟩
  have hbase_mem (j : Fin m) (k : Fin 2) :
      up u (fun i => proj ((w i).pts j) k) ∈ S := by
    have hg := he (fun i => (w i).pts j (ax k)) (fun i => by
      fin_cases k
      · exact (hbase i j).1
      · exact (hbase i j).2.1)
    have hg3 := he (fun i => (w i).pts j 3) (fun i => (hbase i j).2.2)
    have hm := S.mul_mem hg (S.inv_mem hg3)
    rw [up, ← Ultrafield.mk_inv, ← map_mul, Pi.mul_def] at hm
    convert hm using 1
    refine congrArg (up u) (funext fun i => ?_)
    fin_cases k <;> simp [proj, frame, ax, div_eq_mul_inv]
  have hext_mem (j : Fin m) : up u (fun i => extCoord i j) ∈ S := by
    choose num hnum_eq hnum_le using fun i => hext i j
    have hnumS := he num hnum_le
    have hg3 := he (fun i => (w i).pts j 3) (fun i => (hbase i j).2.2)
    have hpowS : (up u (fun i => ((w i).pts j 3 : ℚ))) ^ extDenPow ∈ S :=
      pow_mem hg3 extDenPow
    have hm := S.mul_mem hnumS (S.inv_mem hpowS)
    rw [← map_pow (up u), up, ← Ultrafield.mk_inv, ← map_mul] at hm
    convert hm using 1
    refine congrArg (up u) (funext fun i => ?_)
    rw [hnum_eq i, div_eq_mul_inv]
    rfl
  have hi : generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j) ≤ T := by
    refine adjoin_le_iff.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨j, rfl⟩
      match j with
      | none =>
        exact he (d := 2 * K + 1) (fun i => slope (w i).size K) (fun _ => by simp [slope])
      | some (j, k) => exact hbase_mem j k
    · rintro _ ⟨j, rfl⟩
      exact hext_mem j
  exact fun a => Ultrafield.mem_bddHeight.mp (show a.val ∈ S from hi a.property)

theorem supply_batch {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ}
    {m K l n : ℕ} [NeZero m] {κ : Type} [Fintype κ] {ι : Type}
    {u : Ultrafilter ι} {w : ι → SieveBatch chartPred guardPart m K l n}
    (ht : Tendsto (fun i => (w i).size) u atTop)
    (hi : AlgebraicIndependent ℚ (batchCoordinates u w))
    (extCoord : ι → Fin m → ℚ)
    (hcheap : ∀ a : generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j),
      ∃ C, ∀ᶠ i in u, height (a.val.rep i) ≤ C * Real.log (w i).size)
    (hb : IsTranscendenceBasis ℚ
      (basePoints (batchCoordinates u w) (fun j => up u fun i => extCoord i j)))
    (ordPairE : Fin m → κ → Fin 2 →
      generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j))
    (ordJacE : Fin m → κ →
      generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j))
    (resDenomE : Fin m →
      generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j))
    (ordValidE : Fin m → κ → Prop)
    (hresE : ∀ j : Fin m, resDenomE j ≠ 0)
    (hordE_ne : ∀ (j : Fin m) (k : κ) (r : Fin 2), ordPairE j k r ≠ 0)
    (hjacE_ne : ∀ (j : Fin m) (k : κ), ordValidE j k → ordJacE j k ≠ 0)
    (harea : ∀ (j : Fin m) (k : κ),
      area (pd hb j 0) (pd hb j 1) (ordPairE j k) = ordJacE j k / resDenomE j)
    (hoff : ∀ (j k : Fin m), k < j → ∀ (r s : Fin 2) (l : κ),
      logDer (pd hb j r) (ordPairE k l s) = 0)
    (ordPairQ : ι → Fin m → κ → Fin 2 → ℚ)
    (ordJacQ : ι → Fin m → κ → ℚ)
    (resDenomQ : ι → Fin m → ℚ)
    (ordValidQ : ι → Fin m → κ → Prop)
    (hpair_up : ∀ (j : Fin m) (k : κ) (r : Fin 2),
      up u (fun i => ordPairQ i j k r) =
        (generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j)).val.toRingHom
          (ordPairE j k r))
    (hjac_up : ∀ (j : Fin m) (k : κ),
      up u (fun i => ordJacQ i j k) =
        (generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j)).val.toRingHom
          (ordJacE j k))
    (hres_up : ∀ j : Fin m,
      up u (fun i => resDenomQ i j) =
        (generated (batchCoordinates u w) (fun j => up u fun i => extCoord i j)).val.toRingHom
          (resDenomE j))
    (hvalid_up : ∀ᶠ i in u, ∀ (j : Fin m) (k : κ), ordValidQ i j k → ordValidE j k) :
    ∀ᶠ i in u, (∀ j : Slot m, (w i).coord j ≠ 0) ∧
      (∀ j : Fin m, shear (w i).coord j ≠ 0) ∧
      (∀ sel : Place ℚ → ShearedMode κ m, (∀ v, modeValid (ordValidQ i) (sel v)) →
        (∑ᶠ v, v.weight * (Real.log (v.abv
          (modeJac (ordJacQ i) (resDenomQ i) (w i).coord (sel v))) -
            penalty v (modeFunctions (ordPairQ i) (w i).coord (sel v)))) ≤
              Real.log (w i).size) := by
  let z0 := batchCoordinates u w
  let c0 : Fin m → Limit u := fun j => up u fun i => extCoord i j
  let E := generated z0 c0
  let φ : E →+* Limit u := E.val.toRingHom
  let z := basePoints z0 c0
  have : Algebra.EssFiniteType ℚ E := fin_generated z0 c0
  have hzval (j : Slot m) : up u (fun i => (w i).coord j) = φ (z j) := rfl
  have hshearval (j : Fin m) :
      up u (fun i => shear (w i).coord j) = φ (shear z j) := by
    have he (k : Fin m) : up u (fun i => linear (w i).coord k) = φ (linear z k) := by
      unfold linear
      rw [map_add φ, map_mul φ, ← hzval, ← hzval, ← hzval, ← map_mul, ← map_add]
      rfl
    by_cases hj : j = 0
    · simpa [shear, hj] using hzval (some (0, 0))
    simp only [shear, hj, ite_false]
    rw [map_sub φ, ← he, ← he, ← map_sub]
    rfl
  have hfval (a : ShearedMode κ m) (j : Slot m) :
      up u (fun i => modeFunctions (ordPairQ i) (w i).coord a j) =
        φ (modeFunctions ordPairE z a j) := by
    rcases j with _ | ⟨j, k⟩
    · exact hzval none
    cases a with
    | none =>
      fin_cases k
      · exact hshearval j
      · exact hzval (some (j, 1))
    | some f => exact hpair_up j (f j) k
  have hres_φ (j : Fin m) : up u (fun i => resDenomQ i j) = φ (resDenomE j) :=
    hres_up j
  have hlocalval (a : ShearedMode κ m) (j : Fin m) :
      up u (fun i => modeLocalJac (ordJacQ i) (resDenomQ i) (w i).coord j a) =
        φ (modeLocalJac ordJacE resDenomE z j a) := by
    cases a with
    | none =>
      simp [modeLocalJac, div_eq_mul_inv, through_mul, through_inv,
        hshearval, hzval, hres_φ]
    | some f => exact hjac_up j (f j)
  have hjval (a : ShearedMode κ m) :
      up u (fun i => modeJac (ordJacQ i) (resDenomQ i) (w i).coord a) =
        φ (modeJac ordJacE resDenomE z a) := by
    simp only [modeJac, div_eq_mul_inv, through_mul, through_inv, through_prod,
      hzval, hlocalval, hres_φ, map_prod, map_mul, map_inv₀]
  have hvalid : ∀ᶠ i in u, ∀ a : ShearedMode κ m,
      modeValid (ordValidQ i) a → modeValid ordValidE a := by
    filter_upwards [hvalid_up] with i hiv a ha
    cases a with
    | none => trivial
    | some f => exact fun j => hiv j (f j) (ha j)
  let A := {a : ShearedMode κ m // modeValid ordValidE a}
  have : Nonempty A := ⟨⟨none, trivial⟩⟩
  have hm (a : A) := modeAvailable hb.1.ne_zero (shear_ne hb) hresE hordE_ne hjacE_ne a.property
  have hdet (a : A) := modeDeterminant hb ordPairE ordJacE resDenomE hresE harea hoff a.val
  let sc (i : ι) : ℝ := Real.log (w i).size
  have hsc : Tendsto sc u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  have cost : NegligibleFieldCost u sc (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => zero_lt_one, fun _ => hsc.eventually (eventually_ge_atTop _)⟩
  have hJ := relativeJacobianBound (F := fun _ => ℚ) (E := fun _ => ℚ)
    (rep_eval φ) ⟨1, fun _ => (Module.finrank_self ℚ).le⟩
    hsc cost hcheap (kaehlerBasis hb)
    (fun a : A => modeFunctions ordPairE z a.val) (fun a => (hm a).1)
    (fun a => modeJac ordJacE resDenomE z a.val) hdet (fun a => (hm a).2)
    zero_lt_one
  have he_f := eventually_all.mpr fun a => eventually_all.mpr fun j =>
    Ultrafield.mk_eq_iff.mp (hfval a j)
  have he_j := eventually_all.mpr fun a => Ultrafield.mk_eq_iff.mp (hjval a)
  have hest : ∀ᶠ i in u, ∀ sel : Place ℚ → ShearedMode κ m,
      (∀ v, modeValid (ordValidQ i) (sel v)) →
        (∑ᶠ v, v.weight * (Real.log (v.abv
          (modeJac (ordJacQ i) (resDenomQ i) (w i).coord (sel v))) -
            penalty v (modeFunctions (ordPairQ i) (w i).coord (sel v)))) ≤
              Real.log (w i).size := by
    filter_upwards [hJ, hvalid, he_f, he_j] with i hJ hv hef hej sel hsel
    specialize hJ (fun v => ⟨sel v, hv _ (hsel v)⟩)
    rw [charge_self, zero_add, one_mul] at hJ
    have hh (a : ShearedMode κ m) :
        modeFunctions (ordPairQ i) (w i).coord a =
          fun j => (φ (modeFunctions ordPairE z a j)).rep i := funext (hef a)
    simpa only [hej, hh, sc] using hJ
  have hc_ne : ∀ᶠ i in u, ∀ j : Slot m, (w i).coord j ≠ 0 :=
    eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp (hi.ne_zero j)
  have hs_ne : ∀ᶠ i in u, ∀ j : Fin m, shear (w i).coord j ≠ 0 := by
    refine eventually_all.mpr fun j => Ultrafield.mk_ne_zero.mp ?_
    rw [show (Ultrafield.mk (u := u) fun i => shear (w i).coord j) = _ from hshearval j]
    exact (map_ne_zero_iff φ φ.injective).mpr (shear_ne hb j)
  filter_upwards [hc_ne, hs_ne, hest] with i hci hsi hei
  exact ⟨hci, hsi, hei⟩

/-! ## Unified placewise chart selection and product-formula balance -/

section ProductFormulaBalance
open Real

def sieveBaseline (e : Place ℚ → ℝ) (archExtra : ℝ) (X K : ℕ) (x3 : ℤ) (v : Place ℚ) : ℝ :=
  log (v.abv x3) - arch v (K * log X) - e v - arch v archExtra

lemma select_batch {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ}
    {m K l n : ℕ} [NeZero m] {κ : Type}
    (w : SieveBatch chartPred guardPart m K l n)
    (hlast : ∀ i : Fin m, w.pts i 3 ≠ 0)
    (hcoord_ne : ∀ j : Slot m, w.coord j ≠ 0)
    (hshear_ne : ∀ i : Fin m, shear w.coord i ≠ 0)
    (ordPair : Fin m → κ → Fin 2 → ℚ) (ordJac : Fin m → κ → ℚ)
    (resDenom : Fin m → ℚ) (ordValid : Fin m → κ → Prop)
    (e : Place ℚ → ℝ) (he_nn : ∀ v, 0 ≤ e v) (archExtra : ℝ)
    (hres_unit : ∀ (v : FinPlace ℚ), v.abv w.modulus ≠ 1 → ∀ i : Fin m, v.abv (resDenom i) = 1)
    (hord_bound : ∀ (v : Place ℚ) (i : Fin m), ∃ k : κ, ordValid i k ∧
      sieveBaseline e archExtra w.size K (w.pts i 3) v + penalty v (ordPair i k) ≤
        log (v.abv (ordJac i k)))
    (v : Place ℚ) :
    ∃ a : ShearedMode κ m, modeValid ordValid a ∧
      ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v +
        (∑ i : Fin m, sieveBaseline e archExtra w.size K (w.pts i 3) v) +
          penalty v (modeFunctions ordPair w.coord a) ≤
            ∑ i : Fin m, log (v.abv (modeLocalJac ordJac resDenom w.coord i a)) := by
  by_cases hc : contribution w.modulus v = 0
  · rw [hc, mul_zero, zero_sub]
    choose k hk hl using hord_bound v
    refine ⟨some k, hk, ?_⟩
    have hb : ∑ i : Fin m, (sieveBaseline e archExtra w.size K (w.pts i 3) v +
        penalty v (modePair ordPair w.coord i (some k))) ≤
          ∑ i : Fin m, log (v.abv (modeLocalJac ordJac resDenom w.coord i (some k))) :=
      sum_le_sum fun i _ => hl i
    rw [sum_add_distrib] at hb
    linarith only [hb, w.function_cost ordPair v (some k)]
  cases v with
  | inf v => exact (hc (contribution_inf v _)).elim
  | fin v =>
    have hv : v.abv w.modulus ≠ 1 := by
      intro he
      apply hc
      rw [show Place.fin v = v.place from rfl, contribution_fin, ord,
        show v.place.abv = v.abv from rfl, he, log_one, neg_zero]
    refine ⟨none, trivial, ?_⟩
    have hu : ∑ i : Fin m, sieveBaseline e archExtra w.size K (w.pts i 3) v.place ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      rw [sieveBaseline, arch_eq_zero (by simp [Place.IsInf, FinPlace.place]),
        arch_eq_zero (by simp [Place.IsInf, FinPlace.place]),
        show v.place.abv = v.abv from rfl, (w.units v hv i).1, log_one, sub_zero, sub_zero]
      exact sub_nonpos.mpr (he_nn _)
    rw [show Place.fin v = v.place from rfl, contribution_fin]
    refine le_trans ?_ (w.special_sum hlast hcoord_ne hshear_ne ordPair ordJac resDenom v hv
      (hres_unit v hv))
    exact add_le_add_left ((add_le_of_nonpos_right hu).trans
      (sub_le_self _ (w.parameter_cost v.place).1)) _

lemma log_modeJac {κ : Type} {m : ℕ} [NeZero m]
    {ordJac : Fin m → κ → ℚ} {resDenom : Fin m → ℚ} {z : Slot m → ℚ}
    {ordValid : Fin m → κ → Prop}
    (hz : ∀ j : Slot m, z j ≠ 0) (hs : ∀ i : Fin m, shear z i ≠ 0)
    (hres : ∀ i : Fin m, resDenom i ≠ 0)
    (hjac : ∀ (i : Fin m) (k : κ), ordValid i k → ordJac i k ≠ 0)
    (v : Place ℚ) {a : ShearedMode κ m} (ha : modeValid ordValid a) :
    log (v.abv (modeJac ordJac resDenom z a)) =
      -log (v.abv (z none)) +
        ((∑ i : Fin m, log (v.abv (modeLocalJac ordJac resDenom z i a))) -
          ∑ i : Fin m, log (v.abv (resDenom i))) := by
  have hloc (i : Fin m) : modeLocalJac ordJac resDenom z i a ≠ 0 :=
    modeLocalJac_ne hz hs hres hjac ha i
  have hn (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) :=
    (v.abv.pos (div_ne_zero (hloc i) (hres i))).ne'
  rw [modeJac, map_mul, map_prod,
    log_mul (v.abv.pos (inv_ne_zero (hz none))).ne' (prod_ne_zero_iff.mpr hn),
    map_inv₀, log_inv, log_prod hn, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [map_div₀, log_div (v.abv.pos (hloc i)).ne' (v.abv.pos (hres i)).ne']

theorem balance_bound_batch {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ}
    {m K l n : ℕ} [NeZero m] {κ : Type} [Fintype κ]
    (w : SieveBatch chartPred guardPart m K l n)
    (hlast : ∀ i : Fin m, w.pts i 3 ≠ 0)
    (hcoord_ne : ∀ j : Slot m, w.coord j ≠ 0)
    (hshear_ne : ∀ i : Fin m, shear w.coord i ≠ 0)
    (ordPair : Fin m → κ → Fin 2 → ℚ) (ordJac : Fin m → κ → ℚ)
    (resDenom : Fin m → ℚ) (ordValid : Fin m → κ → Prop)
    (hres : ∀ i : Fin m, resDenom i ≠ 0)
    (hord_ne : ∀ (i : Fin m) (k : κ) (j : Fin 2), ordPair i k j ≠ 0)
    (hjac_ne : ∀ (i : Fin m) (k : κ), ordValid i k → ordJac i k ≠ 0)
    (e : Place ℚ → ℝ) (he_light : Light e) (he_nn : ∀ v, 0 ≤ e v) (archExtra : ℝ)
    (hres_unit : ∀ (v : FinPlace ℚ), v.abv w.modulus ≠ 1 → ∀ i : Fin m, v.abv (resDenom i) = 1)
    (hord_bound : ∀ (v : Place ℚ) (i : Fin m), ∃ k : κ, ordValid i k ∧
      sieveBaseline e archExtra w.size K (w.pts i 3) v + penalty v (ordPair i k) ≤
        log (v.abv (ordJac i k)))
    (hest : ∀ sel : Place ℚ → ShearedMode κ m, (∀ v, modeValid ordValid (sel v)) →
      (∑ᶠ v, v.weight * (log (v.abv (modeJac ordJac resDenom w.coord (sel v))) -
        penalty v (modeFunctions ordPair w.coord (sel v)))) ≤ log w.size) :
    ((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - mean e - archExtra) ≤ log w.size := by
  choose sel ha hl using select_batch w hlast hcoord_ne hshear_ne
    ordPair ordJac resDenom ordValid e he_nn archExtra hres_unit hord_bound
  let bal (v : Place ℚ) : ℝ :=
    ((m : ℝ) - 2) * contribution w.modulus v - contribution w.parameter v +
      (∑ i : Fin m, sieveBaseline e archExtra w.size K (w.pts i 3) v) -
        log (v.abv (w.coord none)) - ∑ i : Fin m, log (v.abv (resDenom i))
  have hb_i (i : Fin m) : HasMean (sieveBaseline e archExtra w.size K (w.pts i 3))
      (0 - K * log w.size - mean e - archExtra) :=
    (((hasMean_log (P := Place ℚ) (w.pts i 3 : ℚ)).sub (hasMean_arch _)).sub
      he_light.hasMean).sub (hasMean_arch _)
  have hbal_mean : HasMean bal (((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - mean e - archExtra)) := by
    have hh := (((((contribution_mean w.modulus).const_mul ((m : ℝ) - 2)).sub
      (contribution_mean w.parameter)).add (hasMean_sum (s := univ)
        (f := fun i v => sieveBaseline e archExtra w.size K (w.pts i 3) v)
        (m := fun _ => 0 - (K : ℝ) * log w.size - mean e - archExtra)
        (fun i _ => hb_i i))).sub (hasMean_log (w.coord none))).sub
          (hasMean_sum (s := univ)
            (f := fun i v => log (v.abv (resDenom i)))
            (m := fun _ => 0)
            (fun i _ => hasMean_log _))
    dsimp [bal]
    simpa only [abv_place, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_zero, sub_zero] using hh
  let g (v : Place ℚ) := log (v.abv (modeJac ordJac resDenom w.coord (sel v))) -
    penalty v (modeFunctions ordPair w.coord (sel v))
  have hg : HasMean g (mean g) := by
    refine ⟨(light_place _).mpr ?_, rfl⟩
    exact (finiteSupport_log (modeJac ordJac resDenom w.coord) sel).sub
      (finiteSupport_penalty (modeFunctions_ne hcoord_ne hshear_ne hord_ne) sel)
  refine (hbal_mean.le hg ?_).trans (hest sel ha)
  intro v
  dsimp [g, bal]
  rw [log_modeJac hcoord_ne hshear_ne hres hjac_ne v (ha v)]
  linarith only [hl v]

lemma contradict_batch_balance {chartPred : ℕ → Point → Prop} {guardPart : Point → ℤ}
    {m K l n : ℕ} (w : SieveBatch chartPred guardPart m K l n)
    (hm : 2 ≤ m)
    (gain : (m : ℝ) * K + 2 * K + 3 ≤ (m - 2 : ℝ) * n * l)
    {lossConst : ℝ} (hbig : (m : ℝ) * lossConst < log w.size)
    (hbal : ((m : ℝ) - 2) * log w.modulus - log w.parameter +
      m * (0 - K * log w.size - lossConst) ≤ log w.size) :
    False := by
  rw [SieveBatch.parameter, Nat.cast_pow, log_pow] at hbal
  push_cast at hbal
  have hy : 0 ≤ log w.size := log_nonneg (by
    exact_mod_cast (show 1 ≤ w.size from le_trans (by decide) w.pos))
  have hz : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hbal, hbig, mul_le_mul_of_nonneg_right gain hy,
    mul_le_mul_of_nonneg_left w.log_modulus (sub_nonneg.mpr hz)]

end ProductFormulaBalance

end TruthMines.Core.NumberTheory.SurfaceSieve

end
