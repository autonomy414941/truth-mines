module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.JacobianConjecture.Defs
public import TruthMines.Results.JacobianConjecture.CaseOneDiagonalNormalization
public import TruthMines.Results.JacobianConjecture.CaseOneRightEdgePuiseux
public import TruthMines.Results.JacobianConjecture.CaseOneQwPoly3
public import TruthMines.Results.JacobianConjecture.CaseOneGridP
public import TruthMines.Results.JacobianConjecture.CaseOneGridQ
public import TruthMines.Results.JacobianConjecture.CaseOneRhsC
public import TruthMines.Results.JacobianConjecture.CaseOneLeftInversesB
public import TruthMines.Results.JacobianConjecture.CaseOneNullstellensatzCertificates
public import TruthMines.Results.JacobianConjecture.Proposition43LaurentReduction


/-!
# Unconditional Two-Corner Case 1 and Pre-Inversion Case (c) Exclusion for `(72, 108)`

Over every field `K` of characteristic zero, there exist no bivariate polynomials
`P, Q ∈ K[x, y]` and nonzero scalar `κ ∈ K` supported in the GGHV Proposition 4.3 Case 1 lattice
polygons `inCaseOnePolygonP` and `inCaseOnePolygonQ` satisfying `coeffXY P 8 14 ≠ 0`,
`coeffXY P 8 16 ≠ 0`, and `jacobianBracket P Q = C κ * X 0 ^ 2`.

Combined with `exists_preInversionC_laurentKeller_iff_caseOne` and `prop43_phi3_top_edge_cut`
(`Proposition43LaurentReduction.lean`), this unconditionally eliminates pre-inversion Case (c) and
pre-`φ₃` Case (c) Laurent Keller pairs in `L^{(1)} = K[x^{±1}, y]` assuming only the `φ₃`-forced
right-edge corners `P₁.coeff (48, 14) ≠ 0` and `P₁.coeff (56, 16) ≠ 0` (removing the unforced
`(0, 0), (0, 8), (0, 12)` Newton polygon vertex assumptions of McCrary's `NewtonNFc`), and unifies
all three Proposition 4.3 pre-inversion cases `(a)`, `(b)`, and `(c)` in `L^{(1)}`.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

section ListAndCertificateHelpers

private theorem qw_eval_ne_zero_of_inv_ok {K : Type*} [Field K] [CharZero K] {w : K}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    {a aInv : Qw} {aDen : Int}
    (hok : ((Qw.mul a aInv == Qw.ofInt aDen) && decide (0 < aDen)) = true) :
    Qw.eval w a ≠ 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  intro h0
  have hmul := congrArg (Qw.eval w) hok.1
  rw [Qw.eval_mul hw, h0, zero_mul, Qw.eval_ofInt] at hmul
  have hden_ne : (aDen : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hok.2)
  exact hden_ne hmul.symm

private theorem eval_eq_of_isZero_sub {R : Type*} [CommRing R] (w u0 u1 u2 : R)
    {p q : QwPoly3} (h : QwPoly3.isZero (QwPoly3.sub p q) = true) :
    QwPoly3.eval w u0 u1 u2 p = QwPoly3.eval w u0 u1 u2 q := by
  have h0 := QwPoly3.eval_eq_zero_of_isZero w u0 u1 u2 h
  rw [QwPoly3.eval_sub] at h0
  exact sub_eq_zero.mp h0

private theorem eval_dotQw_congr {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0) (u0 u1 u2 : R) :
    ∀ (ws : List Qw) (ps qs : List QwPoly3),
      ps.length = qs.length →
      isZeroPolyList (subPolyList ps qs) = true →
      QwPoly3.eval w u0 u1 u2 (QwPoly3.dotQw ws ps) =
        QwPoly3.eval w u0 u1 u2 (QwPoly3.dotQw ws qs)
  | [], _, _, _, _ => by simp [QwPoly3.dotQw]
  | _ :: _, [], [], _, _ => rfl
  | _ :: _, [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], hlen, _ => by simp at hlen
  | c :: ws, p :: ps, q :: qs, hlen, h => by
      simp only [subPolyList, isZeroPolyList, Bool.and_eq_true] at h
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [QwPoly3.dotQw, QwPoly3.eval_add, QwPoly3.eval_smulQw hw,
        eval_eq_of_isZero_sub w u0 u1 u2 h.1,
        eval_dotQw_congr hw u0 u1 u2 ws ps qs hlen h.2]

private theorem eval_foldl_qw_add {R : Type*} [CommRing R] {α : Type*}
    (w : R) (f : α → Qw) :
    ∀ (xs : List α) (init : Qw),
      Qw.eval w (xs.foldl (fun acc x => Qw.add acc (f x)) init) =
        Qw.eval w init + (xs.map fun x => Qw.eval w (f x)).sum
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons,
        eval_foldl_qw_add w f xs (Qw.add init (f x)), Qw.eval_add]
      ring

private theorem eval_computeNegKnownPoly_aux {R : Type*} [CommRing R]
    (w u0 u1 u2 : R) (s : ℕ) (om : Int) :
    ∀ (entries : List ((ℕ × ℕ) × (ℕ × ℕ) × Int)) (acc : QwPoly3),
      QwPoly3.eval w u0 u1 u2
        (entries.foldl (fun a entry =>
          if isUnknownPairAtBand s entry then a
          else
            let d12 := certBandDen (bandDepthP entry.1.1 entry.1.2) *
              certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2)
            let scale := (om / d12) * entry.2.2
            QwPoly3.add a (QwPoly3.smulInt scale
              (QwPoly3.mul (certGridP entry.1.1 entry.1.2)
                (certGridQ entry.2.1.1 entry.2.1.2)))) acc) =
      QwPoly3.eval w u0 u1 u2 acc +
        (entries.map fun entry =>
          if isUnknownPairAtBand s entry then (0 : R)
          else
            let d12 := certBandDen (bandDepthP entry.1.1 entry.1.2) *
              certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2)
            let scale := (om / d12) * entry.2.2
            QwPoly3.eval w u0 u1 u2
              (QwPoly3.smulInt scale
                (QwPoly3.mul (certGridP entry.1.1 entry.1.2)
                  (certGridQ entry.2.1.1 entry.2.1.2)))).sum
  | [], acc => by simp
  | entry :: entries, acc => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hunk : isUnknownPairAtBand s entry = true
      · simp only [hunk, ↓reduceIte,
          eval_computeNegKnownPoly_aux w u0 u1 u2 s om entries acc, zero_add]
      · simp only [hunk, Bool.false_eq_true, ↓reduceIte,
          eval_computeNegKnownPoly_aux w u0 u1 u2 s om entries _, QwPoly3.eval_add]
        ring

private theorem eval_computeNegKnownPoly {R : Type*} [CommRing R]
    (w u0 u1 u2 : R) (s i j : ℕ) :
    QwPoly3.eval w u0 u1 u2 (computeNegKnownPoly s i j) =
      -((bracketPairsAt i j).map fun entry =>
        if isUnknownPairAtBand s entry then (0 : R)
        else
          let d12 := certBandDen (bandDepthP entry.1.1 entry.1.2) *
            certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2)
          let scale := (certBandOmega s / d12) * entry.2.2
          QwPoly3.eval w u0 u1 u2
            (QwPoly3.smulInt scale
              (QwPoly3.mul (certGridP entry.1.1 entry.1.2)
                (certGridQ entry.2.1.1 entry.2.1.2)))).sum := by
  unfold computeNegKnownPoly
  rw [QwPoly3.eval_neg, eval_computeNegKnownPoly_aux, QwPoly3.eval_nil, zero_add]

private theorem list_sum_map_add {R : Type*} [AddCommMonoid R] {α : Type*}
    (xs : List α) (f g : α → R) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

private theorem list_sum_map_mul_left {R : Type*} [Semiring R] {α : Type*}
    (c : R) (xs : List α) (f : α → R) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem list_sum_map_mul_right {R : Type*} [Semiring R] {α : Type*}
    (c : R) (xs : List α) (f : α → R) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]

private theorem list_sum_swap {R : Type*} [AddCommMonoid R] {α β : Type*}
    (xs : List α) (ys : List β) (F : α → β → R) :
    (xs.map fun x => (ys.map fun y => F x y).sum).sum =
      (ys.map fun y => (xs.map fun x => F x y).sum).sum := by
  induction xs with
  | nil =>
      induction ys with
      | nil => rfl
      | cons _ ys ihy =>
          simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, zero_add] at ihy ⊢
          exact ihy
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← list_sum_map_add]

private theorem list_sum_eq_zero_of_forall {R : Type*} [AddCommMonoid R] {α : Type*}
    {xs : List α} {f : α → R} (h : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), add_zero]

private theorem list_sum_eq_single_of_nodup {R : Type*} [AddCommMonoid R] {α : Type*}
    {xs : List α} (hnodup : xs.Nodup) {x₀ : α} (hmem : x₀ ∈ xs) (f : α → R)
    (hzero : ∀ x ∈ xs, x ≠ x₀ → f x = 0) :
    (xs.map f).sum = f x₀ := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      rw [List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp only [List.map_cons, List.sum_cons]
        have hrest : (xs.map f).sum = 0 :=
          list_sum_eq_zero_of_forall fun y hy =>
            hzero y (List.mem_cons_of_mem _ hy) (fun heq => hnodup.1 (heq ▸ hy))
        rw [hrest, add_zero]
      · simp only [List.map_cons, List.sum_cons]
        have hx0 : x ≠ x₀ := fun heq => hnodup.1 (heq ▸ htail)
        rw [hzero x (List.mem_cons_self ..) hx0, zero_add]
        exact ih hnodup.2 htail (fun y hy hne => hzero y (List.mem_cons_of_mem _ hy) hne)

private theorem list_zipWith_sum_swap {R : Type*} [CommRing R] {α β γ : Type*}
    (ws : List α) (ms : List β) (us : List γ)
    (W : α → R) (A : β → γ → R) (X : γ → R) :
    (us.map fun u =>
      (List.zipWith (fun w m => W w * A m u) ws ms).sum * X u).sum =
    (List.zipWith (fun w m =>
      W w * (us.map fun u => A m u * X u).sum) ws ms).sum := by
  induction ws generalizing ms with
  | nil =>
      simp only [List.zipWith_nil_left, List.sum_nil, zero_mul]
      exact list_sum_eq_zero_of_forall fun _ _ => rfl
  | cons w ws ih =>
      cases ms with
      | nil =>
          simp only [List.zipWith_nil_right, List.sum_nil, zero_mul]
          exact list_sum_eq_zero_of_forall fun _ _ => rfl
      | cons m ms =>
          simp only [List.zipWith_cons_cons, List.sum_cons, add_mul]
          rw [list_sum_map_add, ih ms]
          congr 1
          have h1 :
              (us.map fun u => W w * A m u * X u).sum =
                (us.map fun u => W w * (A m u * X u)).sum := by
            simp only [mul_assoc]
          rw [h1, list_sum_map_mul_left]

/-! ### Finite Lattice-Polygon Combinatorial Checks (`decide`) -/

private theorem inCaseOneP_of_bool {a b : ℕ} (h : inCaseOnePBool a b = true) :
    inCaseOnePolygonP a b := by
  unfold inCaseOnePolygonP
  unfold inCaseOnePBool at h
  exact of_decide_eq_true h

private theorem inCaseOnePBool_of_mem {a b : ℕ} (h : inCaseOnePolygonP a b) :
    inCaseOnePBool a b = true := by
  unfold inCaseOnePolygonP at h
  unfold inCaseOnePBool
  exact decide_eq_true h

private theorem inCaseOneQ_of_bool {c d : ℕ} (h : inCaseOneQBool c d = true) :
    inCaseOnePolygonQ c d := by
  unfold inCaseOnePolygonQ
  unfold inCaseOneQBool at h
  exact of_decide_eq_true h

private theorem inCaseOneQBool_of_mem {c d : ℕ} (h : inCaseOnePolygonQ c d) :
    inCaseOneQBool c d = true := by
  unfold inCaseOnePolygonQ at h
  unfold inCaseOneQBool
  exact decide_eq_true h

private theorem certNegKnownRhs_length :
    ∀ s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
      (certNegKnownRhs s).length = (bandMons s).length := by decide

private theorem bandMons_ne_two_zero :
    ∀ s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
      ∀ ij ∈ bandMons s, ij ≠ (2, 0) := by decide

private theorem bandUnknowns_nodup :
    ∀ s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
      (bandUnknowns s).Nodup := by decide

private theorem bandDepthZeroP_cases :
    ∀ a ∈ List.range 9, ∀ b ∈ List.range 17,
      inCaseOnePBool a b = true →
      ¬(a = 0 ∧ b = 0) →
      bandDepthP a b = 0 →
      ∃ k ∈ List.range 8, a = k + 1 ∧ b = 2 * k ∧ certTopP a b = QwPoly.coeff k certCs := by
  decide

private theorem bandDepthZeroQ_cases :
    ∀ c ∈ List.range 13, ∀ d ∈ List.range 25,
      inCaseOneQBool c d = true →
      ¬(c = 0 ∧ d = 0) →
      bandDepthQ c d = 0 →
      ∃ k ∈ List.range 11, c = k + 2 ∧ d = 2 * k + 1 ∧ certTopQ c d = QwPoly.coeff k certGs := by
  decide

private theorem bandUnknown_mem_P :
    ∀ s ∈ ([1, 2, 3, 4, 5, 6] : List ℕ),
      ∀ a ∈ List.range 9, ∀ b ∈ List.range 17,
        inCaseOnePBool a b = true →
        ¬(a = 0 ∧ b = 0) →
        bandDepthP a b = s →
        isPreKnownAtBand s false a b = false →
        (false, a, b) ∈ bandUnknowns s := by decide

private theorem bandUnknown_mem_Q :
    ∀ s ∈ ([1, 2, 3, 4, 5, 6] : List ℕ),
      ∀ c ∈ List.range 13, ∀ d ∈ List.range 25,
        inCaseOneQBool c d = true →
        ¬(c = 0 ∧ d = 0) →
        bandDepthQ c d = s →
        isPreKnownAtBand s true c d = false →
        (true, c, d) ∈ bandUnknowns s := by decide

private theorem bandBracketEntry_known_props :
    ∀ s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
      ∀ ij ∈ bandMons s,
        ∀ entry ∈ bracketPairsAt ij.1 ij.2,
          isUnknownPairAtBand s entry = false →
          inCaseOnePBool entry.1.1 entry.1.2 = true ∧
          inCaseOneQBool entry.2.1.1 entry.2.1.2 = true ∧
          ¬(entry.1.1 = 0 ∧ entry.1.2 = 0) ∧
          ¬(entry.2.1.1 = 0 ∧ entry.2.1.2 = 0) ∧
          (bandDepthP entry.1.1 entry.1.2 < s ∨
            (bandDepthP entry.1.1 entry.1.2 = s ∧
              isPreKnownAtBand s false entry.1.1 entry.1.2 = true)) ∧
          (bandDepthQ entry.2.1.1 entry.2.1.2 < s ∨
            (bandDepthQ entry.2.1.1 entry.2.1.2 = s ∧
              isPreKnownAtBand s true entry.2.1.1 entry.2.1.2 = true)) ∧
          certBandDen (bandDepthP entry.1.1 entry.1.2) *
            certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2) ≠ 0 ∧
          certBandOmega s %
            (certBandDen (bandDepthP entry.1.1 entry.1.2) *
              certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2)) = 0 := by decide

private theorem bandBracketEntry_unknown_props :
    ∀ s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ),
      ∀ ij ∈ bandMons s,
        ∀ entry ∈ bracketPairsAt ij.1 ij.2,
          isUnknownPairAtBand s entry = true →
          inCaseOnePBool entry.1.1 entry.1.2 = true ∧
          inCaseOneQBool entry.2.1.1 entry.2.1.2 = true ∧
          ¬(entry.1.1 = 0 ∧ entry.1.2 = 0) ∧
          ¬(entry.2.1.1 = 0 ∧ entry.2.1.2 = 0) ∧
          (((false, entry.1.1, entry.1.2) ∈ bandUnknowns s ∧
              bandDepthP entry.1.1 entry.1.2 = s ∧
              isPreKnownAtBand s false entry.1.1 entry.1.2 = false ∧
              bandDepthQ entry.2.1.1 entry.2.1.2 = 0) ∨
           ((true, entry.2.1.1, entry.2.1.2) ∈ bandUnknowns s ∧
              bandDepthQ entry.2.1.1 entry.2.1.2 = s ∧
              isPreKnownAtBand s true entry.2.1.1 entry.2.1.2 = false ∧
              bandDepthP entry.1.1 entry.1.2 = 0)) := by decide

end ListAndCertificateHelpers

section BandLadderAndExclusion

variable {K : Type*} [Field K] [CharZero K]

private noncomputable def coeffAt (Pn Qn : MvPolynomial (Fin 2) K) (u : Bool × ℕ × ℕ) : K :=
  if u.1 then coeffXY Qn u.2.1 u.2.2 else coeffXY Pn u.2.1 u.2.2

/-- Uniform lower-band invariant: every active non-origin lattice point at Darboux depth `s`
satisfies `(certBandDen s : K) * coeff = eval (certGrid)`. -/
private def BandGridAt (Pn Qn : MvPolynomial (Fin 2) K) (w u0 u1 u2 : K) (s : ℕ) : Prop :=
  (∀ a b : ℕ, inCaseOnePolygonP a b → ¬(a = 0 ∧ b = 0) → bandDepthP a b = s →
    (certBandDen s : K) * coeffXY Pn a b = QwPoly3.eval w u0 u1 u2 (certGridP a b)) ∧
  (∀ c d : ℕ, inCaseOnePolygonQ c d → ¬(c = 0 ∧ d = 0) → bandDepthQ c d = s →
    (certBandDen s : K) * coeffXY Qn c d = QwPoly3.eval w u0 u1 u2 (certGridQ c d))

omit [CharZero K] in
private theorem bandGridAt_zero
    {Pn Qn : MvPolynomial (Fin 2) K} {w : K} (u0 u1 u2 : K)
    (hPn_band2 : ∀ k < 8, coeffXY Pn (k + 1) (2 * k) = Qw.eval w (QwPoly.coeff k certCs))
    (hQn_band3 : ∀ k < 11, coeffXY Qn (k + 2) (2 * k + 1) = Qw.eval w (QwPoly.coeff k certGs)) :
    BandGridAt Pn Qn w u0 u1 u2 0 := by
  have hDen0 : (certBandDen 0 : K) = 1 := by simp [certBandDen]
  constructor
  · intro a b hPab hne0 hd0
    have ha9 : a < 9 := by have := hPab.1; omega
    have hb17 : b < 17 := by have := hPab.1; have := hPab.2.1; omega
    have hbool : inCaseOnePBool a b = true := inCaseOnePBool_of_mem hPab
    obtain ⟨k, hk_mem, rfl, rfl, _⟩ :=
      bandDepthZeroP_cases a (List.mem_range.mpr ha9) b (List.mem_range.mpr hb17) hbool hne0 hd0
    have hk : k < 8 := List.mem_range.mp hk_mem
    have hall := List.all_eq_true.mp certPreKnown_topP k hk_mem
    rw [hDen0, one_mul, hPn_band2 k hk,
      eval_eq_of_isZero_sub w u0 u1 u2 hall, QwPoly3.eval_ofQw]
  · intro c d hQcd hne0 hd0
    have hc13 : c < 13 := by have := hQcd.1; omega
    have hd25 : d < 25 := by have := hQcd.1; have := hQcd.2.1; omega
    have hbool : inCaseOneQBool c d = true := inCaseOneQBool_of_mem hQcd
    obtain ⟨k, hk_mem, rfl, rfl, _⟩ :=
      bandDepthZeroQ_cases c (List.mem_range.mpr hc13) d (List.mem_range.mpr hd25) hbool hne0 hd0
    have hk : k < 11 := List.mem_range.mp hk_mem
    have hall := List.all_eq_true.mp certPreKnown_topQ k hk_mem
    rw [hDen0, one_mul, hQn_band3 k hk,
      eval_eq_of_isZero_sub w u0 u1 u2 hall, QwPoly3.eval_ofQw]

omit [CharZero K] in
private theorem topBandP_eval
    {Pn : MvPolynomial (Fin 2) K} {w : K}
    (hPn_band2 : ∀ k < 8, coeffXY Pn (k + 1) (2 * k) = Qw.eval w (QwPoly.coeff k certCs))
    {a b : ℕ} (hPab : inCaseOnePBool a b = true) (hne0 : ¬(a = 0 ∧ b = 0))
    (hd0 : bandDepthP a b = 0) :
    coeffXY Pn a b = Qw.eval w (certTopP a b) := by
  have hP' : inCaseOnePolygonP a b := inCaseOneP_of_bool hPab
  have ha9 : a < 9 := by have := hP'.1; omega
  have hb17 : b < 17 := by have := hP'.1; have := hP'.2.1; omega
  obtain ⟨k, hk_mem, rfl, rfl, htop⟩ :=
    bandDepthZeroP_cases a (List.mem_range.mpr ha9) b (List.mem_range.mpr hb17) hPab hne0 hd0
  rw [htop, hPn_band2 k (List.mem_range.mp hk_mem)]

omit [CharZero K] in
private theorem topBandQ_eval
    {Qn : MvPolynomial (Fin 2) K} {w : K}
    (hQn_band3 : ∀ k < 11, coeffXY Qn (k + 2) (2 * k + 1) = Qw.eval w (QwPoly.coeff k certGs))
    {c d : ℕ} (hQcd : inCaseOneQBool c d = true) (hne0 : ¬(c = 0 ∧ d = 0))
    (hd0 : bandDepthQ c d = 0) :
    coeffXY Qn c d = Qw.eval w (certTopQ c d) := by
  have hQ' : inCaseOnePolygonQ c d := inCaseOneQ_of_bool hQcd
  have hc13 : c < 13 := by have := hQ'.1; omega
  have hd25 : d < 25 := by have := hQ'.1; have := hQ'.2.1; omega
  obtain ⟨k, hk_mem, rfl, rfl, htop⟩ :=
    bandDepthZeroQ_cases c (List.mem_range.mpr hc13) d (List.mem_range.mpr hd25) hQcd hne0 hd0
  rw [htop, hQn_band3 k (List.mem_range.mp hk_mem)]

private theorem preKnown_grid_eq
    {Pn Qn : MvPolynomial (Fin 2) K} {w : K}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    (hQn_band3 : ∀ k < 11, coeffXY Qn (k + 2) (2 * k + 1) = Qw.eval w (QwPoly.coeff k certGs))
    (hP815 : coeffXY Pn 8 15 = 2)
    (hP816 : coeffXY Pn 8 16 = 1)
    (hRelQ1122 :
      coeffXY Qn 11 22 =
        2 * coeffXY Qn 11 21 - 3 * coeffXY Qn 11 20 + 4 * coeffXY Qn 11 19)
    (hRelP614 :
      4 * (coeffXY Pn 6 10 - coeffXY Pn 6 11 + coeffXY Pn 6 12 -
            coeffXY Pn 6 13 + coeffXY Pn 6 14) =
        (-12 * coeffXY Pn 7 12 + 13 * coeffXY Pn 7 13 -
          14 * coeffXY Pn 7 14 + 15 * coeffXY Pn 7 15) ^ 2)
    {s : ℕ} (hs : s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ))
    (hPrev : ∀ r < s, BandGridAt Pn Qn w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20) r)
    (isQ : Bool) (a b : ℕ) (hpre : isPreKnownAtBand s isQ a b = true) :
    (certBandDen s : K) * coeffAt Pn Qn (isQ, a, b) =
      QwPoly3.eval w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20)
        (certGridAt (isQ, a, b)) := by
  let u0 := coeffXY Qn 11 20
  let u1 := coeffXY Qn 11 21
  let u2 := coeffXY Qn 10 20
  have hs123 := certPreKnown_s123
  simp only [Bool.and_eq_true] at hs123
  rcases hs123 with ⟨⟨⟨⟨⟨h1P, h1Q⟩, h2P⟩, h2Q⟩, h3Q0⟩, h3Q1⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- s = 1
    simp only [isPreKnownAtBand, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hpre
    rcases hpre with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · dsimp [coeffAt, certGridAt]
      rw [hP815, eval_eq_of_isZero_sub w u0 u1 u2 h1P, QwPoly3.eval_ofInt]
      push_cast; ring
    · dsimp [coeffAt, certGridAt]
      rw [eval_eq_of_isZero_sub w u0 u1 u2 h1Q]
      simp only [QwPoly3.eval, QwPoly2.eval, QwPoly1.eval, Qw.eval, Qw.zero, Qw.ofInt,
        certBandDen, u0]
      push_cast; ring
  · -- s = 2
    simp only [isPreKnownAtBand, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hpre
    rcases hpre with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · dsimp [coeffAt, certGridAt]
      rw [hP816, mul_one, eval_eq_of_isZero_sub w u0 u1 u2 h2P, QwPoly3.eval_ofInt]
    · dsimp [coeffAt, certGridAt]
      rw [eval_eq_of_isZero_sub w u0 u1 u2 h2Q]
      simp only [QwPoly3.eval, QwPoly2.eval, QwPoly1.eval, Qw.eval, Qw.ofInt,
        certBandDen, u1]
      push_cast; ring
  · -- s = 3
    simp only [isPreKnownAtBand, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpre
    rcases hpre with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · dsimp [coeffAt, certGridAt]
      rw [eval_eq_of_isZero_sub w u0 u1 u2 h3Q0]
      simp only [QwPoly3.eval, QwPoly2.eval, QwPoly1.eval, Qw.eval, Qw.ofInt,
        certBandDen, u2]
      push_cast; ring
    · dsimp [coeffAt, certGridAt]
      have hQ1119 : coeffXY Qn 11 19 = Qw.eval w (QwPoly.coeff 9 certGs) :=
        hQn_band3 9 (by omega)
      have hGs9 : QwPoly.coeff 9 certGs = ⟨1620, 972, (-378), 0, 162⟩ := by decide
      rw [hRelQ1122, hQ1119, hGs9, eval_eq_of_isZero_sub w u0 u1 u2 h3Q1]
      simp only [QwPoly3.eval, QwPoly2.eval, QwPoly1.eval, Qw.eval, Qw.ofInt,
        certBandDen, u0, u1]
      push_cast; ring
  · -- s = 4: P(6, 14) from hRelP614!
    simp only [isPreKnownAtBand, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hpre
    rcases hpre with ⟨⟨rfl, rfl⟩, rfl⟩
    dsimp [coeffAt, certGridAt]
    have hs4 := certPreKnown_s4_P614
    simp only [Bool.and_eq_true, beq_iff_eq] at hs4
    rcases hs4 with ⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩, hpoly⟩
    have hdiv0 : (certL3 / certBandDen 0) * certBandDen 0 = certL3 :=
      Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd0)
    have hdiv1 : (certL3 / certBandDen 1) * certBandDen 1 = certL3 :=
      Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd1)
    have hdiv2 : (certL3 / certBandDen 2) * certBandDen 2 = certL3 :=
      Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd2)
    have hdiv3 : (certL3 / certBandDen 3) * certBandDen 3 = certL3 :=
      Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd3)
    have hp712 := (hPrev 0 (by omega)).1 7 12 (by unfold inCaseOnePolygonP; omega) (by omega) rfl
    have hp713 := (hPrev 1 (by omega)).1 7 13 (by unfold inCaseOnePolygonP; omega) (by omega) rfl
    have hp714 := (hPrev 2 (by omega)).1 7 14 (by unfold inCaseOnePolygonP; omega) (by omega) rfl
    have hp715 := (hPrev 3 (by omega)).1 7 15 (by unfold inCaseOnePolygonP; omega) (by omega) rfl
    have hp610 := (hPrev 0 (by omega)).1 6 10 (by unfold inCaseOnePolygonP; omega) (by omega) rfl
    have hp611 := (hPrev 1 (by omega)).1 6 11 (by unfold inCaseOnePolygonP; omega) (by omega) rfl
    have hp612 := (hPrev 2 (by omega)).1 6 12 (by unfold inCaseOnePolygonP; omega) (by omega) rfl
    have hp613 := (hPrev 3 (by omega)).1 6 13 (by unfold inCaseOnePolygonP; omega) (by omega) rfl
    have hP7_ev :
        QwPoly3.eval w u0 u1 u2 certScaledP7Prime =
          (certL3 : K) * (-12 * coeffXY Pn 7 12 + 13 * coeffXY Pn 7 13 -
            14 * coeffXY Pn 7 14 + 15 * coeffXY Pn 7 15) := by
      unfold certScaledP7Prime
      simp only [QwPoly3.eval_add, QwPoly3.eval_smulInt]
      change (((-12) * (certL3 / certBandDen 0) : Int) : K) *
            QwPoly3.eval w u0 u1 u2 (certGridP 7 12) +
          (((13 * (certL3 / certBandDen 1) : Int) : K) *
            QwPoly3.eval w u0 u1 u2 (certGridP 7 13)) +
          (((((-14) * (certL3 / certBandDen 2) : Int) : K) *
            QwPoly3.eval w u0 u1 u2 (certGridP 7 14)) +
          (((15 * (certL3 / certBandDen 3) : Int) : K) *
            QwPoly3.eval w u0 u1 u2 (certGridP 7 15))) = _
      rw [← hp712, ← hp713, ← hp714, ← hp715]
      have hc0 : ((certL3 / certBandDen 0 : Int) : K) * (certBandDen 0 : K) = (certL3 : K) := by
        exact_mod_cast hdiv0
      have hc1 : ((certL3 / certBandDen 1 : Int) : K) * (certBandDen 1 : K) = (certL3 : K) := by
        exact_mod_cast hdiv1
      have hc2 : ((certL3 / certBandDen 2 : Int) : K) * (certBandDen 2 : K) = (certL3 : K) := by
        exact_mod_cast hdiv2
      have hc3 : ((certL3 / certBandDen 3 : Int) : K) * (certBandDen 3 : K) = (certL3 : K) := by
        exact_mod_cast hdiv3
      push_cast
      linear_combination
        -12 * coeffXY Pn 7 12 * hc0 + 13 * coeffXY Pn 7 13 * hc1 -
          14 * coeffXY Pn 7 14 * hc2 + 15 * coeffXY Pn 7 15 * hc3
    have hP6_ev :
        QwPoly3.eval w u0 u1 u2 certScaledP6Known =
          (certL3 : K) * (coeffXY Pn 6 10 - coeffXY Pn 6 11 +
            coeffXY Pn 6 12 - coeffXY Pn 6 13) := by
      unfold certScaledP6Known
      simp only [QwPoly3.eval_add, QwPoly3.eval_smulInt]
      change ((certL3 / certBandDen 0 : Int) : K) *
            QwPoly3.eval w u0 u1 u2 (certGridP 6 10) +
          (((-(certL3 / certBandDen 1) : Int) : K) *
            QwPoly3.eval w u0 u1 u2 (certGridP 6 11)) +
          ((((certL3 / certBandDen 2 : Int) : K) *
            QwPoly3.eval w u0 u1 u2 (certGridP 6 12)) +
          (((-(certL3 / certBandDen 3) : Int) : K) *
            QwPoly3.eval w u0 u1 u2 (certGridP 6 13))) = _
      rw [← hp610, ← hp611, ← hp612, ← hp613]
      have hc0 : ((certL3 / certBandDen 0 : Int) : K) * (certBandDen 0 : K) = (certL3 : K) := by
        exact_mod_cast hdiv0
      have hc1 : ((certL3 / certBandDen 1 : Int) : K) * (certBandDen 1 : K) = (certL3 : K) := by
        exact_mod_cast hdiv1
      have hc2 : ((certL3 / certBandDen 2 : Int) : K) * (certBandDen 2 : K) = (certL3 : K) := by
        exact_mod_cast hdiv2
      have hc3 : ((certL3 / certBandDen 3 : Int) : K) * (certBandDen 3 : K) = (certL3 : K) := by
        exact_mod_cast hdiv3
      push_cast
      linear_combination
        coeffXY Pn 6 10 * hc0 - coeffXY Pn 6 11 * hc1 +
          coeffXY Pn 6 12 * hc2 - coeffXY Pn 6 13 * hc3
    have hId := eval_eq_of_isZero_sub w u0 u1 u2 hpoly
    simp only [QwPoly3.eval_smulInt, QwPoly3.eval_sub, QwPoly3.eval_mul hw,
      hP7_ev, hP6_ev] at hId
    push_cast at hId
    have hL3_ne : (certL3 : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt certL3_pos)
    have hfac_ne : (4 : K) * (certL3 : K) * (certL3 : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hL3_ne) hL3_ne
    apply mul_left_cancel₀ hfac_ne
    linear_combination (certBandDen 4 : K) * (certL3 : K) ^ 2 * hRelP614 - hId
  · cases hpre
  · cases hpre
  · cases hpre

/-- **Universal `Qw`-linear combination identity at Darboux band `s ∈ {1, ..., 7}`**:
taking any `Qw`-linear combination `weights` of `[Pn, Qn]_{i, j} = 0` across `(i, j) ∈ bandMons s`
and multiplying by `certBandOmega s` separates cleanly into the unknown linear part
`linCombUnknownCoeff s weights u` and `QwPoly3.dotQw weights (certNegKnownRhs s)`. -/
private theorem band_linear_combination_identity
    {Pn Qn : MvPolynomial (Fin 2) K} {w κn : K}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    (hPn : SupportedIn inCaseOnePolygonP Pn)
    (hQn : SupportedIn inCaseOnePolygonQ Qn)
    (hBr : jacobianBracket Pn Qn = MvPolynomial.C κn * MvPolynomial.X 0 ^ 2)
    (hPn_band2 : ∀ k < 8, coeffXY Pn (k + 1) (2 * k) = Qw.eval w (QwPoly.coeff k certCs))
    (hQn_band3 : ∀ k < 11, coeffXY Qn (k + 2) (2 * k + 1) = Qw.eval w (QwPoly.coeff k certGs))
    {s : ℕ} (hs : s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ))
    (hPrev : ∀ r < s, BandGridAt Pn Qn w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20) r)
    (hPreS : ∀ (isQ : Bool) (a b : ℕ), isPreKnownAtBand s isQ a b = true →
      (certBandDen s : K) * coeffAt Pn Qn (isQ, a, b) =
        QwPoly3.eval w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20)
          (certGridAt (isQ, a, b)))
    (weights : List Qw) :
    ((bandUnknowns s).map fun u =>
      Qw.eval w (linCombUnknownCoeff s weights u) *
        ((certBandOmega s : K) * coeffAt Pn Qn u)).sum =
    QwPoly3.eval w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20)
      (QwPoly3.dotQw weights (certNegKnownRhs s)) := by
  let u0 := coeffXY Qn 11 20
  let u1 := coeffXY Qn 11 21
  let u2 := coeffXY Qn 10 20
  let om := certBandOmega s
  -- Step 1: prove the per-row identity for every ij ∈ bandMons s
  have hRow : ∀ ij ∈ bandMons s,
      ((bandUnknowns s).map fun u =>
        Qw.eval w (rowUnknownCoeff s ij.1 ij.2 u) *
          ((om : K) * coeffAt Pn Qn u)).sum =
      QwPoly3.eval w u0 u1 u2 (computeNegKnownPoly s ij.1 ij.2) := by
    intro ij hij
    have hne20 : ij ≠ (2, 0) := bandMons_ne_two_zero s hs ij hij
    have hBr0 : coeffXY (jacobianBracket Pn Qn) ij.1 ij.2 = 0 := by
      rw [hBr]
      unfold coeffXY
      rw [MvPolynomial.coeff_C_mul]
      have hx2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 =
          MvPolynomial.monomial (xyExp 2 0) 1 := by
        simpa using X_zero_pow_mul_X_one_pow (R := K) 2 0
      rw [hx2, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        obtain ⟨hi2, hj0⟩ := xyExp_inj heq
        exact hne20 (Prod.ext hi2.symm hj0.symm)
      · simp
    rw [coeffXY_jacobianBracket_eq_sum_bracketPairsAt hPn hQn ij.1 ij.2] at hBr0
    have hScaled0 :
        ((bracketPairsAt ij.1 ij.2).map fun entry =>
          (om : K) * ((entry.2.2 : K) * coeffXY Pn entry.1.1 entry.1.2 *
            coeffXY Qn entry.2.1.1 entry.2.1.2)).sum = 0 := by
      rw [list_sum_map_mul_left, hBr0, mul_zero]
    -- Match each entry ∈ bracketPairsAt ij.1 ij.2
    have hEntrySplit :
        ∀ entry ∈ bracketPairsAt ij.1 ij.2,
          (om : K) * ((entry.2.2 : K) * coeffXY Pn entry.1.1 entry.1.2 *
            coeffXY Qn entry.2.1.1 entry.2.1.2) =
          ((bandUnknowns s).map fun u =>
            Qw.eval w (pairCoeffForUnknown s u entry) *
              ((om : K) * coeffAt Pn Qn u)).sum +
          (if isUnknownPairAtBand s entry then (0 : K)
           else
             let d12 := certBandDen (bandDepthP entry.1.1 entry.1.2) *
               certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2)
             let scale := (om / d12) * entry.2.2
             QwPoly3.eval w u0 u1 u2
               (QwPoly3.smulInt scale
                 (QwPoly3.mul (certGridP entry.1.1 entry.1.2)
                   (certGridQ entry.2.1.1 entry.2.1.2)))) := by
      intro entry hentry
      by_cases hunk : isUnknownPairAtBand s entry = true
      · simp only [hunk, ↓reduceIte, add_zero]
        obtain ⟨hPab, hQcd, hPne0, hQne0, hcases⟩ :=
          bandBracketEntry_unknown_props s hs ij hij entry hentry hunk
        have hnodup := bandUnknowns_nodup s hs
        rcases hcases with ⟨hmemP, hdP, hpreP, hdQ0⟩ | ⟨hmemQ, hdQ, hpreQ, hdP0⟩
        · rw [list_sum_eq_single_of_nodup hnodup hmemP]
          · have hQtop := topBandQ_eval hQn_band3 hQcd hQne0 hdQ0
            have hpc : pairCoeffForUnknown s (false, entry.1.1, entry.1.2) entry =
                Qw.smul entry.2.2 (certTopQ entry.2.1.1 entry.2.1.2) := by
              unfold pairCoeffForUnknown
              simp [hdP, hpreP]
            have hca : coeffAt Pn Qn (false, entry.1.1, entry.1.2) =
                coeffXY Pn entry.1.1 entry.1.2 := rfl
            rw [hpc, hca, Qw.eval_smul, hQtop]
            ring
          · intro u _ hne
            have hpc0 : pairCoeffForUnknown s u entry = Qw.zero := by
              unfold pairCoeffForUnknown
              rcases u with ⟨isQ, ua, ub⟩
              cases isQ
              · have hne_ab : ¬(entry.1.1 = ua ∧ entry.1.2 = ub) := by
                  rintro ⟨rfl, rfl⟩; exact hne rfl
                have hdec : decide (entry.1.1 = ua ∧ entry.1.2 = ub ∧
                    bandDepthP entry.1.1 entry.1.2 = s) = false :=
                  decide_eq_false (fun h => hne_ab ⟨h.1, h.2.1⟩)
                simp [hdec]
              · have hnotQ : ¬(bandDepthQ entry.2.1.1 entry.2.1.2 = s) := by
                  have hs_pos : 0 < s := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                    omega
                  omega
                have hdec : decide (entry.2.1.1 = ua ∧ entry.2.1.2 = ub ∧
                    bandDepthQ entry.2.1.1 entry.2.1.2 = s) = false :=
                  decide_eq_false (fun h => hnotQ h.2.2)
                simp [hdec]
            rw [hpc0, Qw.eval_zero, zero_mul]
        · rw [list_sum_eq_single_of_nodup hnodup hmemQ]
          · have hPtop := topBandP_eval hPn_band2 hPab hPne0 hdP0
            have hpc : pairCoeffForUnknown s (true, entry.2.1.1, entry.2.1.2) entry =
                Qw.smul entry.2.2 (certTopP entry.1.1 entry.1.2) := by
              unfold pairCoeffForUnknown
              simp [hdQ, hpreQ]
            have hca : coeffAt Pn Qn (true, entry.2.1.1, entry.2.1.2) =
                coeffXY Qn entry.2.1.1 entry.2.1.2 := rfl
            rw [hpc, hca, Qw.eval_smul, hPtop]
            ring
          · intro u _ hne
            have hpc0 : pairCoeffForUnknown s u entry = Qw.zero := by
              unfold pairCoeffForUnknown
              rcases u with ⟨isQ, uc, ud⟩
              cases isQ
              · have hnotP : ¬(bandDepthP entry.1.1 entry.1.2 = s) := by
                  have hs_pos : 0 < s := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                    omega
                  omega
                have hdec : decide (entry.1.1 = uc ∧ entry.1.2 = ud ∧
                    bandDepthP entry.1.1 entry.1.2 = s) = false :=
                  decide_eq_false (fun h => hnotP h.2.2)
                simp [hdec]
              · have hne_cd : ¬(entry.2.1.1 = uc ∧ entry.2.1.2 = ud) := by
                  rintro ⟨rfl, rfl⟩; exact hne rfl
                have hdec : decide (entry.2.1.1 = uc ∧ entry.2.1.2 = ud ∧
                    bandDepthQ entry.2.1.1 entry.2.1.2 = s) = false :=
                  decide_eq_false (fun h => hne_cd ⟨h.1, h.2.1⟩)
                simp [hdec]
            rw [hpc0, Qw.eval_zero, zero_mul]
      · have hunkF : isUnknownPairAtBand s entry = false :=
          Bool.eq_false_iff.mpr hunk
        simp only [hunkF, Bool.false_eq_true, ↓reduceIte]
        have hUnkSum0 :
            ((bandUnknowns s).map fun u =>
              Qw.eval w (pairCoeffForUnknown s u entry) *
                ((om : K) * coeffAt Pn Qn u)).sum = 0 := by
          refine list_sum_eq_zero_of_forall fun u _ => ?_
          have hpair0 : pairCoeffForUnknown s u entry = Qw.zero := by
            unfold isUnknownPairAtBand at hunkF
            simp only [Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq] at hunkF
            unfold pairCoeffForUnknown
            rcases u with ⟨isQ, ua, ub⟩
            cases isQ
            · by_cases heq : entry.1.1 = ua ∧ entry.1.2 = ub ∧ bandDepthP entry.1.1 entry.1.2 = s
              · have hp : (!isPreKnownAtBand s false entry.1.1 entry.1.2) = false := hunkF.1 heq.2.2
                simp [hp]
              · have hdec : decide (entry.1.1 = ua ∧ entry.1.2 = ub ∧
                    bandDepthP entry.1.1 entry.1.2 = s) = false := decide_eq_false heq
                simp [hdec]
            · by_cases heq : entry.2.1.1 = ua ∧ entry.2.1.2 = ub ∧
                  bandDepthQ entry.2.1.1 entry.2.1.2 = s
              · have hq : (!isPreKnownAtBand s true entry.2.1.1 entry.2.1.2) = false := hunkF.2 heq.2.2
                simp [hq]
              · have hdec : decide (entry.2.1.1 = ua ∧ entry.2.1.2 = ub ∧
                    bandDepthQ entry.2.1.1 entry.2.1.2 = s) = false := decide_eq_false heq
                simp [hdec]
          rw [hpair0, Qw.eval_zero, zero_mul]
        rw [hUnkSum0, zero_add]
        obtain ⟨hPab, hQcd, hPne0, hQne0, hPdepth, hQdepth, _, hmod0⟩ :=
          bandBracketEntry_known_props s hs ij hij entry hentry hunkF
        have hPgrid :
            (certBandDen (bandDepthP entry.1.1 entry.1.2) : K) *
              coeffXY Pn entry.1.1 entry.1.2 =
            QwPoly3.eval w u0 u1 u2 (certGridP entry.1.1 entry.1.2) := by
          rcases hPdepth with hlt | ⟨heq, hpre⟩
          · exact (hPrev _ hlt).1 _ _ (inCaseOneP_of_bool hPab) hPne0 rfl
          · rw [heq]
            exact hPreS false entry.1.1 entry.1.2 hpre
        have hQgrid :
            (certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2) : K) *
              coeffXY Qn entry.2.1.1 entry.2.1.2 =
            QwPoly3.eval w u0 u1 u2 (certGridQ entry.2.1.1 entry.2.1.2) := by
          rcases hQdepth with hlt | ⟨heq, hpre⟩
          · exact (hPrev _ hlt).2 _ _ (inCaseOneQ_of_bool hQcd) hQne0 rfl
          · rw [heq]
            exact hPreS true entry.2.1.1 entry.2.1.2 hpre
        have hdiv :
            (om / (certBandDen (bandDepthP entry.1.1 entry.1.2) *
              certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2))) *
            (certBandDen (bandDepthP entry.1.1 entry.1.2) *
              certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2)) = om :=
          Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod0)
        have hdivK :
            ((om / (certBandDen (bandDepthP entry.1.1 entry.1.2) *
              certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2)) : Int) : K) *
            ((certBandDen (bandDepthP entry.1.1 entry.1.2) : K) *
              (certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2) : K)) = (om : K) := by
          exact_mod_cast hdiv
        simp only [QwPoly3.eval_smulInt, QwPoly3.eval_mul hw, ← hPgrid, ← hQgrid]
        push_cast
        linear_combination
          -(entry.2.2 : K) * coeffXY Pn entry.1.1 entry.1.2 *
            coeffXY Qn entry.2.1.1 entry.2.1.2 * hdivK
    have hMapEq :
        ((bracketPairsAt ij.1 ij.2).map fun entry =>
          (om : K) * ((entry.2.2 : K) * coeffXY Pn entry.1.1 entry.1.2 *
            coeffXY Qn entry.2.1.1 entry.2.1.2)) =
        ((bracketPairsAt ij.1 ij.2).map fun entry =>
          ((bandUnknowns s).map fun u =>
            Qw.eval w (pairCoeffForUnknown s u entry) *
              ((om : K) * coeffAt Pn Qn u)).sum +
          (if isUnknownPairAtBand s entry then (0 : K)
           else
             let d12 := certBandDen (bandDepthP entry.1.1 entry.1.2) *
               certBandDen (bandDepthQ entry.2.1.1 entry.2.1.2)
             let scale := (om / d12) * entry.2.2
             QwPoly3.eval w u0 u1 u2
               (QwPoly3.smulInt scale
                 (QwPoly3.mul (certGridP entry.1.1 entry.1.2)
                   (certGridQ entry.2.1.1 entry.2.1.2))))) :=
      List.map_congr_left hEntrySplit
    rw [hMapEq, list_sum_map_add, list_sum_swap] at hScaled0
    have hUnkCollapse :
        ((bandUnknowns s).map fun u =>
          ((bracketPairsAt ij.1 ij.2).map fun entry =>
            Qw.eval w (pairCoeffForUnknown s u entry) *
              ((om : K) * coeffAt Pn Qn u)).sum).sum =
        ((bandUnknowns s).map fun u =>
          Qw.eval w (rowUnknownCoeff s ij.1 ij.2 u) *
            ((om : K) * coeffAt Pn Qn u)).sum := by
      congr 1
      refine List.map_congr_left fun u _ => ?_
      rw [list_sum_map_mul_right]
      congr 1
      unfold rowUnknownCoeff
      rw [eval_foldl_qw_add, Qw.eval_zero, zero_add]
    rw [hUnkCollapse] at hScaled0
    rw [eval_computeNegKnownPoly]
    linear_combination hScaled0
  -- Step 2: take the `weights` linear combination across `bandMons s`
  have hLin :
      ((bandUnknowns s).map fun u =>
        Qw.eval w (linCombUnknownCoeff s weights u) *
          ((om : K) * coeffAt Pn Qn u)).sum =
      (List.zipWith (fun wt ij =>
        Qw.eval w wt * QwPoly3.eval w u0 u1 u2 (computeNegKnownPoly s ij.1 ij.2))
        weights (bandMons s)).sum := by
    have hFoldAdd : ∀ (xs : List Qw) (init : Qw),
        Qw.eval w (xs.foldl Qw.add init) =
          Qw.eval w init + (xs.map (Qw.eval w)).sum :=
      eval_foldl_qw_add w id
    have hUnfold :
        ((bandUnknowns s).map fun u =>
          Qw.eval w (linCombUnknownCoeff s weights u) *
            ((om : K) * coeffAt Pn Qn u)).sum =
        ((bandUnknowns s).map fun u =>
          (List.zipWith (fun wt ij =>
            Qw.eval w wt * Qw.eval w (rowUnknownCoeff s ij.1 ij.2 u))
            weights (bandMons s)).sum *
          ((om : K) * coeffAt Pn Qn u)).sum := by
      congr 1
      refine List.map_congr_left fun u _ => ?_
      congr 1
      unfold linCombUnknownCoeff
      rw [hFoldAdd, Qw.eval_zero, zero_add, List.map_zipWith]
      simp only [Qw.eval_mul hw]
    rw [hUnfold, list_zipWith_sum_swap]
    have hZipCongr :
        ∀ (ws : List Qw) (ms : List (ℕ × ℕ)),
          (∀ ij ∈ ms, ij ∈ bandMons s) →
          (List.zipWith (fun wt ij =>
            Qw.eval w wt * ((bandUnknowns s).map fun u =>
              Qw.eval w (rowUnknownCoeff s ij.1 ij.2 u) *
                ((om : K) * coeffAt Pn Qn u)).sum) ws ms).sum =
          (List.zipWith (fun wt ij =>
            Qw.eval w wt * QwPoly3.eval w u0 u1 u2 (computeNegKnownPoly s ij.1 ij.2))
            ws ms).sum := by
      intro ws
      induction ws with
      | nil => intros; simp
      | cons wt ws ih =>
          intro ms hms
          cases ms with
          | nil => simp
          | cons ij ms =>
              simp only [List.zipWith_cons_cons, List.sum_cons]
              rw [hRow ij (hms ij (List.mem_cons_self ..)),
                ih ms (fun x hx => hms x (List.mem_cons_of_mem _ hx))]
    exact hZipCongr weights (bandMons s) (fun _ h => h)
  rw [hLin]
  have hDotRhs :
      QwPoly3.eval w u0 u1 u2 (QwPoly3.dotQw weights (certNegKnownRhs s)) =
      QwPoly3.eval w u0 u1 u2
        (QwPoly3.dotQw weights ((bandMons s).map fun ij => computeNegKnownPoly s ij.1 ij.2)) :=
    eval_dotQw_congr hw u0 u1 u2 weights _ _
      (by rw [List.length_map]; exact certNegKnownRhs_length s hs)
      (certNegKnownRhs_ok s hs)
  rw [hDotRhs, QwPoly3.eval_dotQw hw]
  have hZipMap :
      ∀ (ws : List Qw) (ms : List (ℕ × ℕ)),
        List.zipWith (fun wt ij =>
          Qw.eval w wt * QwPoly3.eval w u0 u1 u2 (computeNegKnownPoly s ij.1 ij.2)) ws ms =
        List.zipWith (fun c p =>
          Qw.eval w c * QwPoly3.eval w u0 u1 u2 p) ws
          (ms.map fun ij => computeNegKnownPoly s ij.1 ij.2) := by
    intro ws
    induction ws with
    | nil => intro ms; simp
    | cons wt ws ih =>
        intro ms
        cases ms with
        | nil => simp
        | cons ij ms => simp [ih ms]
  rw [hZipMap]

/-- Generic inductive step solving Darboux band `s ∈ {1, ..., 6}` via its `decide`-checked
left-inverse rows `checkBandRow`. -/
private theorem bandGridAt_step
    {Pn Qn : MvPolynomial (Fin 2) K} {w κn : K}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    (hPn : SupportedIn inCaseOnePolygonP Pn)
    (hQn : SupportedIn inCaseOnePolygonQ Qn)
    (hBr : jacobianBracket Pn Qn = MvPolynomial.C κn * MvPolynomial.X 0 ^ 2)
    (hPn_band2 : ∀ k < 8, coeffXY Pn (k + 1) (2 * k) = Qw.eval w (QwPoly.coeff k certCs))
    (hQn_band3 : ∀ k < 11, coeffXY Qn (k + 2) (2 * k + 1) = Qw.eval w (QwPoly.coeff k certGs))
    (hP815 : coeffXY Pn 8 15 = 2)
    (hP816 : coeffXY Pn 8 16 = 1)
    (hRelQ1122 :
      coeffXY Qn 11 22 =
        2 * coeffXY Qn 11 21 - 3 * coeffXY Qn 11 20 + 4 * coeffXY Qn 11 19)
    (hRelP614 :
      4 * (coeffXY Pn 6 10 - coeffXY Pn 6 11 + coeffXY Pn 6 12 -
            coeffXY Pn 6 13 + coeffXY Pn 6 14) =
        (-12 * coeffXY Pn 7 12 + 13 * coeffXY Pn 7 13 -
          14 * coeffXY Pn 7 14 + 15 * coeffXY Pn 7 15) ^ 2)
    {s : ℕ} (hs6 : s ∈ ([1, 2, 3, 4, 5, 6] : List ℕ))
    {uDiag uDiagInv : Qw} {uDiagDen : Int}
    (hInv : ((Qw.mul uDiag uDiagInv == Qw.ofInt uDiagDen) && decide (0 < uDiagDen)) = true)
    (hRows : ∀ target ∈ bandUnknowns s, ∃ uRow : List Qw,
      checkBandRow s uDiag uRow target = true)
    (hPrev : ∀ r < s, BandGridAt Pn Qn w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20) r) :
    BandGridAt Pn Qn w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20) s := by
  let u0 := coeffXY Qn 11 20
  let u1 := coeffXY Qn 11 21
  let u2 := coeffXY Qn 10 20
  have hs7 : s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs6 ⊢
    omega
  have hPreS := fun isQ a b hpre =>
    preKnown_grid_eq hw hQn_band3 hP815 hP816 hRelQ1122 hRelP614 hs7 hPrev isQ a b hpre
  have huDiag_ne : Qw.eval w uDiag ≠ 0 := qw_eval_ne_zero_of_inv_ok hw hInv
  have hOm_ne : (certBandOmega s : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (ne_of_gt (certBandOmega_pos s hs7))
  have hUnkSolve : ∀ target ∈ bandUnknowns s,
      (certBandDen s : K) * coeffAt Pn Qn target =
        QwPoly3.eval w u0 u1 u2 (certGridAt target) := by
    intro target htarget
    obtain ⟨uRow, hchk⟩ := hRows target htarget
    unfold checkBandRow at hchk
    simp only [Bool.and_eq_true] at hchk
    have hLin :=
      band_linear_combination_identity hw hPn hQn hBr hPn_band2 hQn_band3 hs7 hPrev hPreS uRow
    have hOneHot :
        ((bandUnknowns s).map fun u =>
          Qw.eval w (linCombUnknownCoeff s uRow u) *
            ((certBandOmega s : K) * coeffAt Pn Qn u)).sum =
        Qw.eval w uDiag * ((certBandOmega s : K) * coeffAt Pn Qn target) := by
      rw [list_sum_eq_single_of_nodup (bandUnknowns_nodup s hs7) htarget]
      · have hself := List.all_eq_true.mp hchk.1 target htarget
        simp only [beq_iff_eq, ↓reduceIte] at hself
        rw [hself]
      · intro u hu hne
        have hother := List.all_eq_true.mp hchk.1 u hu
        simp only [beq_iff_eq, hne, ↓reduceIte] at hother
        rw [hother, Qw.eval_zero, zero_mul]
    rw [hOneHot] at hLin
    have hPoly := eval_eq_of_isZero_sub w u0 u1 u2 hchk.2
    simp only [QwPoly3.eval_smulInt, QwPoly3.eval_smulQw hw] at hPoly
    rw [← hLin] at hPoly
    apply mul_left_cancel₀ (mul_ne_zero huDiag_ne hOm_ne)
    linear_combination hPoly
  constructor
  · intro a b hPab hne0 hd
    by_cases hpre : isPreKnownAtBand s false a b = true
    · exact hPreS false a b hpre
    · have hpreF : isPreKnownAtBand s false a b = false := Bool.eq_false_iff.mpr hpre
      have ha9 : a < 9 := by have := hPab.1; omega
      have hb17 : b < 17 := by have := hPab.1; have := hPab.2.1; omega
      have hmem := bandUnknown_mem_P s hs6 a (List.mem_range.mpr ha9) b (List.mem_range.mpr hb17)
        (inCaseOnePBool_of_mem hPab) hne0 hd hpreF
      exact hUnkSolve (false, a, b) hmem
  · intro c d hQcd hne0 hd
    by_cases hpre : isPreKnownAtBand s true c d = true
    · exact hPreS true c d hpre
    · have hpreF : isPreKnownAtBand s true c d = false := Bool.eq_false_iff.mpr hpre
      have hc13 : c < 13 := by have := hQcd.1; omega
      have hd25 : d < 25 := by have := hQcd.1; have := hQcd.2.1; omega
      have hmem := bandUnknown_mem_Q s hs6 c (List.mem_range.mpr hc13) d (List.mem_range.mpr hd25)
        (inCaseOneQBool_of_mem hQcd) hne0 hd hpreF
      exact hUnkSolve (true, c, d) hmem

/-- Generic cokernel-annihilation lemma: each `decide`-checked left-annihilator `checkCokerRow`
at band `s ∈ {5, 6, 7}` forces `QwPoly3.eval w u0 u1 u2 cPoly = 0`. -/
private theorem coker_eval_eq_zero
    {Pn Qn : MvPolynomial (Fin 2) K} {w κn : K}
    (hw : w ^ 5 - w ^ 4 + 3 * w ^ 3 + 3 * w ^ 2 + 26 = 0)
    (hPn : SupportedIn inCaseOnePolygonP Pn)
    (hQn : SupportedIn inCaseOnePolygonQ Qn)
    (hBr : jacobianBracket Pn Qn = MvPolynomial.C κn * MvPolynomial.X 0 ^ 2)
    (hPn_band2 : ∀ k < 8, coeffXY Pn (k + 1) (2 * k) = Qw.eval w (QwPoly.coeff k certCs))
    (hQn_band3 : ∀ k < 11, coeffXY Qn (k + 2) (2 * k + 1) = Qw.eval w (QwPoly.coeff k certGs))
    (hP815 : coeffXY Pn 8 15 = 2)
    (hP816 : coeffXY Pn 8 16 = 1)
    (hRelQ1122 :
      coeffXY Qn 11 22 =
        2 * coeffXY Qn 11 21 - 3 * coeffXY Qn 11 20 + 4 * coeffXY Qn 11 19)
    (hRelP614 :
      4 * (coeffXY Pn 6 10 - coeffXY Pn 6 11 + coeffXY Pn 6 12 -
            coeffXY Pn 6 13 + coeffXY Pn 6 14) =
        (-12 * coeffXY Pn 7 12 + 13 * coeffXY Pn 7 13 -
          14 * coeffXY Pn 7 14 + 15 * coeffXY Pn 7 15) ^ 2)
    (hAll7 : ∀ r < 7, BandGridAt Pn Qn w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20) r)
    {s : ℕ} (hs : s ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ)) (hs_le : s ≤ 7)
    {alpha alphaInv : Qw} {alphaDen : Int} {beta : Qw} {lam : List Qw} {cPoly : QwPoly3}
    (hchk : checkCokerRow s alpha alphaInv alphaDen beta lam cPoly = true) :
    QwPoly3.eval w (coeffXY Qn 11 20) (coeffXY Qn 11 21) (coeffXY Qn 10 20) cPoly = 0 := by
  let u0 := coeffXY Qn 11 20
  let u1 := coeffXY Qn 11 21
  let u2 := coeffXY Qn 10 20
  unfold checkCokerRow at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hInv1, hInv2⟩, hAnn⟩, hPoly⟩
  have hAlpha_ne : Qw.eval w alpha ≠ 0 :=
    qw_eval_ne_zero_of_inv_ok (aInv := alphaInv) (aDen := alphaDen) hw (by rw [hInv1, hInv2]; rfl)
  have hPrev : ∀ r < s, BandGridAt Pn Qn w u0 u1 u2 r :=
    fun r hr => hAll7 r (lt_of_lt_of_le hr hs_le)
  have hPreS := fun isQ a b hpre =>
    preKnown_grid_eq hw hQn_band3 hP815 hP816 hRelQ1122 hRelP614 hs hPrev isQ a b hpre
  have hLin :=
    band_linear_combination_identity hw hPn hQn hBr hPn_band2 hQn_band3 hs hPrev hPreS lam
  have hZeroLhs :
      ((bandUnknowns s).map fun u =>
        Qw.eval w (linCombUnknownCoeff s lam u) *
          ((certBandOmega s : K) * coeffAt Pn Qn u)).sum = 0 := by
    refine list_sum_eq_zero_of_forall fun u hu => ?_
    have hz := List.all_eq_true.mp hAnn u hu
    simp only [beq_iff_eq] at hz
    rw [hz, Qw.eval_zero, zero_mul]
  rw [hZeroLhs] at hLin
  change 0 = QwPoly3.eval w u0 u1 u2 (QwPoly3.dotQw lam (certNegKnownRhs s)) at hLin
  have hId := eval_eq_of_isZero_sub w u0 u1 u2 hPoly
  rw [QwPoly3.eval_smulQw hw, QwPoly3.eval_smulQw hw, ← hLin, mul_zero] at hId
  exact (mul_eq_zero.mp hId.symm).resolve_left hAlpha_ne

/-- **Unconditional two-corner Case 1 exclusion**:
over every characteristic-zero field `K`, there exist no bivariate polynomials `P, Q ∈ K[x, y]`
and nonzero scalar `κ ∈ K` supported in `inCaseOnePolygonP` and `inCaseOnePolygonQ` satisfying
`coeffXY P 8 14 ≠ 0`, `coeffXY P 8 16 ≠ 0`, and `[P, Q] = κ x^2`. -/
theorem not_exists_caseOne_twoCorner_jacobian_counterexample :
    ¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧
        SupportedIn inCaseOnePolygonP P ∧
        SupportedIn inCaseOnePolygonQ Q ∧
        coeffXY P 8 14 ≠ 0 ∧
        coeffXY P 8 16 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2 := by
  rintro ⟨P, Q, κ, hκ, hP, hQ, h814, h816, hBr⟩
  obtain ⟨w, κn, Pn, Qn, hw, _, hPn, hQn, hBr_n, hPn_band2, hQn_band3,
    hP814, hP815, hP816, hQ1221, hQ1222, hQ1223, hQ1224⟩ :=
    exists_normalized_caseOne_pair hκ hP hQ h814 h816 hBr
  obtain ⟨hRelQ1122, hRelP614⟩ :=
    caseOne_rightEdge_radical_relations hPn hQn hBr_n
      hP814 hP815 hP816 hQ1221 hQ1222 hQ1223 hQ1224
  let u0 := coeffXY Qn 11 20
  let u1 := coeffXY Qn 11 21
  let u2 := coeffXY Qn 10 20
  have hB0 : BandGridAt Pn Qn w u0 u1 u2 0 :=
    bandGridAt_zero u0 u1 u2 hPn_band2 hQn_band3
  have hB1 : BandGridAt Pn Qn w u0 u1 u2 1 :=
    bandGridAt_step hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      (by decide) certUDiag_1_inv_ok certBandStep_1_all
      (fun r hr => by
        obtain rfl : r = 0 := by omega
        exact hB0)
  have hB2 : BandGridAt Pn Qn w u0 u1 u2 2 :=
    bandGridAt_step hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      (by decide) certUDiag_2_inv_ok certBandStep_2_all
      (fun r hr => by
        rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · exact hB0
        · exact hB1)
  have hB3 : BandGridAt Pn Qn w u0 u1 u2 3 :=
    bandGridAt_step hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      (by decide) certUDiag_3_inv_ok certBandStep_3_all
      (fun r hr => by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
        · exact hB0
        · exact hB1
        · exact hB2)
  have hB4 : BandGridAt Pn Qn w u0 u1 u2 4 :=
    bandGridAt_step hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      (by decide) certUDiag_4_inv_ok certBandStep_4_all
      (fun r hr => by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
        · exact hB0
        · exact hB1
        · exact hB2
        · exact hB3)
  have hB5 : BandGridAt Pn Qn w u0 u1 u2 5 :=
    bandGridAt_step hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      (by decide) certUDiag_5_inv_ok certBandStep_5_all
      (fun r hr => by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
        · exact hB0
        · exact hB1
        · exact hB2
        · exact hB3
        · exact hB4)
  have hB6 : BandGridAt Pn Qn w u0 u1 u2 6 :=
    bandGridAt_step hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      (by decide) certUDiag_6_inv_ok certBandStep_6_all
      (fun r hr => by
        rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact hB0
        · exact hB1
        · exact hB2
        · exact hB3
        · exact hB4
        · exact hB5)
  have hAll7 : ∀ r < 7, BandGridAt Pn Qn w u0 u1 u2 r := fun r hr => by
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hB0
    · exact hB1
    · exact hB2
    · exact hB3
    · exact hB4
    · exact hB5
    · exact hB6
  have hC0 : QwPoly3.eval w u0 u1 u2 (certCaseOneC 0) = 0 :=
    coker_eval_eq_zero hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      hAll7 (by decide) (by decide) certCoker_0_ok
  have hC1 : QwPoly3.eval w u0 u1 u2 (certCaseOneC 1) = 0 :=
    coker_eval_eq_zero hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      hAll7 (by decide) (by decide) certCoker_1_ok
  have hC2 : QwPoly3.eval w u0 u1 u2 (certCaseOneC 2) = 0 :=
    coker_eval_eq_zero hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      hAll7 (by decide) (by decide) certCoker_2_ok
  have hC3 : QwPoly3.eval w u0 u1 u2 (certCaseOneC 3) = 0 :=
    coker_eval_eq_zero hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      hAll7 (by decide) (by decide) certCoker_3_ok
  have hC4 : QwPoly3.eval w u0 u1 u2 (certCaseOneC 4) = 0 :=
    coker_eval_eq_zero hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      hAll7 (by decide) (by decide) certCoker_4_ok
  have hC5 : QwPoly3.eval w u0 u1 u2 (certCaseOneC 5) = 0 :=
    coker_eval_eq_zero hw hPn hQn hBr_n hPn_band2 hQn_band3 hP815 hP816 hRelQ1122 hRelP614
      hAll7 (by decide) (by decide) certCoker_5_ok
  have hNull := eval_eq_of_isZero_sub w u0 u1 u2 certCaseOne_nullstellensatz
  rw [QwPoly3.eval_dot hw, QwPoly3.eval_ofQw] at hNull
  simp only [certCaseOneMList, certCaseOneCList, List.zipWith, List.sum_cons, List.sum_nil,
    hC0, hC1, hC2, hC3, hC4, hC5, mul_zero, add_zero] at hNull
  exact qw_eval_ne_zero_of_inv_ok hw certCaseOneS0_inv_ok hNull.symm

/-! ### Unconditional Exclusion of Pre-Inversion & Pre-`φ₃` Case (c) Laurent Keller Pairs
    (Unifying All Three GGHV Proposition 4.3 Cases (a), (b), and (c) in `L^{(1)} = K[x^{±1}, y]`) -/

open TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

/-- **Unconditional nonexistence of pre-inversion Case (c) Laurent Keller pairs in
`L^{(1)} = K[x^{±1}, y]`** (which contains Cases (a) and (b) as sub-polygons
`inPreInversionAbP ⊆ inPreInversionCP`, `inPreInversionAbQ ⊆ inPreInversionCQ`, thereby
unconditionally eliminating **all three** GGHV Proposition 4.3 pre-inversion families in `L^{(1)}`):
over any field `K` of characteristic zero, there exist no Laurent polynomials `P₁, Q₁ ∈ L^{(1)}`
and nonzero scalar `κ ∈ K` supported in `inPreInversionCP` and `inPreInversionCQ` with
`P₁.coeff (48, 14) ≠ 0`, `P₁.coeff (56, 16) ≠ 0`, and `[P₁, Q₁] = C κ`. -/
theorem not_exists_preInversionC_laurentKeller_pair :
    ¬ ∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
        κ ≠ 0 ∧
        LaurentSupportedIn inPreInversionCP P₁ ∧
        LaurentSupportedIn inPreInversionCQ Q₁ ∧
        P₁.coeff (48, 14) ≠ 0 ∧
        P₁.coeff (56, 16) ≠ 0 ∧
        laurentBracket P₁ Q₁ = LaurentPolyY.C κ := by
  intro hex
  exact not_exists_caseOne_twoCorner_jacobian_counterexample
    (exists_preInversionC_laurentKeller_iff_caseOne.mp hex)

/-- **Unconditional nonexistence of pre-`φ₃` Case (c) Laurent Keller pairs in
`L^{(1)} = K[x^{±1}, y]`**: over any field `K` of characteristic zero, there exists no Laurent
Keller pair `[P₂, Q₂] = C κ` (`κ ≠ 0`) with `vWeight (-1) 4 P₂ = 8` and Proposition 4.3 top
leading form `leadForm (-1) 4 P₂ = λ_P y^2 (x^4 y - α)^{14}` (`λ_P ≠ 0`, `α ≠ 0`) whose
`φ₃ = shearAut 4 α` image lands in the full Proposition 4.3 polygons `inPreInversionCP` and
`inPreInversionCQ`. -/
theorem not_exists_preShearC_laurentKeller_pair :
    ¬ ∃ (P₂ Q₂ : LaurentPolyY K) (κ lamP α : K),
        κ ≠ 0 ∧
        lamP ≠ 0 ∧
        α ≠ 0 ∧
        laurentBracket P₂ Q₂ = LaurentPolyY.C κ ∧
        LaurentPolyY.vWeight (-1) 4 P₂ = 8 ∧
        LaurentPolyY.leadForm (-1) 4 P₂ =
          LaurentPolyY.C lamP * LaurentPolyY.Y ^ 2 *
            (LaurentPolyY.monom 4 1 1 - LaurentPolyY.C α) ^ 14 ∧
        LaurentSupportedIn inPreInversionCP (shearAut 4 α P₂) ∧
        LaurentSupportedIn inPreInversionCQ (shearAut 4 α Q₂) := by
  rintro ⟨P₂, Q₂, κ, lamP, α, hκ, hlamP, hα, hBr₂, hvP₂, hleadP₂, hsuppP, hsuppQ⟩
  obtain ⟨_, _, _, _, _, h56, h48, _⟩ := prop43_phi3_top_edge_cut hlamP hα hvP₂ hleadP₂
  have hBr₁ : laurentBracket (shearAut 4 α P₂) (shearAut 4 α Q₂) = LaurentPolyY.C κ :=
    laurentBracket_shearAut_eq_C 4 α κ hBr₂
  exact not_exists_preInversionC_laurentKeller_pair
    ⟨shearAut 4 α P₂, shearAut 4 α Q₂, κ, hκ, hsuppP, hsuppQ, h48, h56, hBr₁⟩

end BandLadderAndExclusion

end TruthMines.JacobianConjecture
