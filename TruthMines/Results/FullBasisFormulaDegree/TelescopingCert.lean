module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import TruthMines.Results.FullBasisFormulaDegree.SpineFactorization

/-!
# Weighted Formal Polynomials and Exponential-Moment Certificates for the `14 / 15` Bound

Supporting algebraic and analytic lemmas for the general-ring `2 · s^(14/15)` probabilistic degree
bound (`B2Formula.probDegree_inv1024_le_pow_14_15` in `UniformDegreeError.lean`):

1. `amplify_choose`: exact binomial-coefficient odd-majority amplification over any commutative
   ring `R`, giving error `((2t + 1).choose (t + 1)) · ε^(t + 1)` (`3 p²` for `3`-majority and
   `10 p³` for `5`-majority).
2. `WPoly`: formal weighted polynomial sums `List (ℝ × MvPolynomial (Fin n) R)` equipped with
   pointwise domination (`DominatedBy`), degree scaling (`DegBounded`), weight truncation
   (`trunc`), bilinear gate lifting (`gateW`), and 1-hole spine lifting (`smallSegW`).
3. Elementary rational and moment-generating-function inequalities at `θ = 14 / 15`,
   `p = 1 / 1024`, `v = 3 p²`, `u = 3 / 5`, and terminal floor `b₀ = 18 / 125 = 0.144`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.FullBasisFormulaDegree

open MvPolynomial Finset Classical
open TruthMines.Core.Probability.ProbabilisticPolynomials

/-! ### Exact binomial odd-majority amplification -/

/-- Odd-majority amplification retaining the exact binomial factor `(2t + 1).choose (t + 1)`
(`3` at `t = 1`, `10` at `t = 2`) over any commutative ring `R`. -/
theorem amplify_choose {R : Type} [CommRing R] {n : ℕ}
    (P : ProbPoly R n) (f : (Fin n → Bool) → Bool) (ε : ℝ) (_hε : 0 ≤ ε)
    (hP : P.Computes f ε) (t : ℕ) :
    ∃ Q : ProbPoly R n,
      Q.Computes f (((2 * t + 1).choose (t + 1) : ℝ) * ε ^ (t + 1)) ∧
      Q.degree ≤ (2 * t + 1) * P.degree := by
  set m := 2 * t + 1 with hm
  let Q : ProbPoly R n :=
    { Ω := Fin m → P.Ω
      poly := fun ω => thr m (fun i => P.poly (ω i)) (t + 1) }
  refine ⟨Q, ?_, ?_⟩
  · intro x
    set Bd : Finset P.Ω := univ.filter (fun ω =>
      MvPolynomial.eval (fun i => bit R (x i)) (P.poly ω) ≠ bit R (f x)) with hBd
    have hsub : univ.filter (fun ω : Q.Ω =>
        MvPolynomial.eval (fun i => bit R (x i)) (Q.poly ω) ≠ bit R (f x)) ⊆
        univ.filter (fun ω : Fin m → P.Ω =>
          t + 1 ≤ (univ.filter (fun i => ω i ∈ Bd)).card) := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      by_contra hlt
      simp only [not_le] at hlt
      apply hω
      change MvPolynomial.eval (fun i => bit R (x i)) (thr m (fun i => P.poly (ω i)) (t + 1)) = _
      rw [map_thr]
      set z : Fin m → R := fun i => MvPolynomial.eval (fun i => bit R (x i)) (P.poly (ω i))
      have hgood : t + 1 ≤ (univ.filter (fun i => z i = bit R (f x))).card := by
        have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
          (p := fun i => ω i ∈ Bd)
        have e : univ.filter (fun i => ¬ ω i ∈ Bd) =
            univ.filter (fun i => z i = bit R (f x)) := by
          ext i; simp [hBd, z]
        rw [e, card_univ, Fintype.card_fin] at h
        omega
      cases hfx : f x
      · rw [hfx] at hgood
        apply thr_zeros
        have hz0 : univ.filter (fun i => z i = bit R false) =
            univ.filter (fun i => z i = 0) := rfl
        rw [hz0] at hgood
        omega
      · rw [hfx] at hgood
        exact thr_ones m z (t + 1) hgood
    have hcount := (Finset.card_le_card hsub).trans (card_many_bad m (t + 1) (by omega) Bd)
    have hB : (Bd.card : ℝ) ≤ ε * Fintype.card P.Ω := hP x
    have hQ : (Fintype.card Q.Ω : ℝ) = (Fintype.card P.Ω : ℝ) ^ m := by
      change ((Fintype.card (Fin m → P.Ω) : ℕ) : ℝ) = _
      rw [Fintype.card_fun, Fintype.card_fin]
      push_cast
      ring
    have hmk : m - (t + 1) = t := by omega
    rw [hmk] at hcount
    unfold ProbPoly.errCount
    calc (((univ.filter (fun ω : Q.Ω => MvPolynomial.eval (fun i => bit R (x i)) (Q.poly ω) ≠
          bit R (f x))).card : ℕ) : ℝ)
        ≤ (m.choose (t + 1) : ℝ) * ((Bd.card : ℝ) ^ (t + 1) * (Fintype.card P.Ω : ℝ) ^ t) := by
          exact_mod_cast hcount
      _ ≤ (m.choose (t + 1) : ℝ) *
          ((ε * Fintype.card P.Ω) ^ (t + 1) * (Fintype.card P.Ω : ℝ) ^ t) := by
          gcongr
      _ = ((2 * t + 1).choose (t + 1) : ℝ) * ε ^ (t + 1) * Fintype.card Q.Ω := by
          rw [hQ, hm]
          ring
  · rw [ProbPoly.degree, Finset.sup_le_iff]
    intro ω _
    apply totalDegree_thr
    intro i
    exact P.totalDegree_le_degree (ω i)

/-! ### Formal weighted polynomial lists (`WPoly`) -/

/-- Formal list of `(weight, polynomial)` terms for tracking multilinear degree budgets prior to
weight truncation. -/
abbrev WPoly (n : ℕ) (R : Type) [CommRing R] := List (ℝ × MvPolynomial (Fin n) R)

namespace WPoly

section Ops

variable {n : ℕ} {R : Type} [CommRing R]

/-- Constant weighted polynomial with formal weight `0`. -/
noncomputable def const (c : R) : WPoly n R :=
  [(0, MvPolynomial.C c)]

/-- Scalar multiple preserving formal weights. -/
noncomputable def scale (c : R) (A : WPoly n R) : WPoly n R :=
  A.map fun p => (p.1, MvPolynomial.C c * p.2)

/-- Formal sum of two weighted polynomial lists. -/
def add (A B : WPoly n R) : WPoly n R :=
  A ++ B

/-- `1 - A` in formal weighted representation. -/
noncomputable def oneSub (A : WPoly n R) : WPoly n R :=
  add (const 1) (scale (-1) A)

/-- `1 - 2 · A` in formal weighted representation. -/
noncomputable def oneSubTwo (A : WPoly n R) : WPoly n R :=
  add (const 1) (scale (-2) A)

/-- Formal Cauchy product adding weights and multiplying polynomials. -/
noncomputable def mul (A B : WPoly n R) : WPoly n R :=
  A.flatMap fun p => B.map fun q => (p.1 + q.1, p.2 * q.2)

/-- Exact bilinear gate interpolant lifted to `WPoly`. -/
noncomputable def gateW (op : Bool → Bool → Bool) (A B : WPoly n R) : WPoly n R :=
  add
    (add
      (add
        (scale (bit R (op false false)) (mul (oneSub A) (oneSub B)))
        (scale (bit R (op false true)) (mul (oneSub A) B)))
      (scale (bit R (op true false)) (mul A (oneSub B))))
    (scale (bit R (op true true)) (mul A B))

/-- Exact 1-hole spine segment lift `b + Δ · (1 - 2 Φ) · z` in `WPoly`, keeping `Bint` separate
from the descendant subtree `U`. -/
noncomputable def smallSegW (Bint BDelta BPhi U : WPoly n R) : WPoly n R :=
  add Bint (mul BDelta (mul (oneSubTwo BPhi) U))

/-- Untruncated polynomial sum. -/
noncomputable def evalSum (A : WPoly n R) : MvPolynomial (Fin n) R :=
  (A.map Prod.snd).sum

/-- Polynomial sum truncated to formal weight at most `W`. -/
noncomputable def trunc (W : ℝ) (A : WPoly n R) : MvPolynomial (Fin n) R :=
  ((A.filter fun p => decide (p.1 ≤ W)).map Prod.snd).sum

lemma evalSum_const (c : R) : evalSum (const (n := n) c) = MvPolynomial.C c := by
  simp [const, evalSum]

lemma evalSum_add (A B : WPoly n R) : evalSum (add A B) = evalSum A + evalSum B := by
  simp [add, evalSum, List.map_append, List.sum_append]

lemma evalSum_scale (c : R) (A : WPoly n R) :
    evalSum (scale c A) = MvPolynomial.C c * evalSum A := by
  induction A with
  | nil => simp [scale, evalSum]
  | cons hd tl ih =>
    simp only [scale, evalSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]

lemma evalSum_oneSub (A : WPoly n R) : evalSum (oneSub A) = 1 - evalSum A := by
  rw [oneSub, evalSum_add, evalSum_const, evalSum_scale]
  simp [sub_eq_add_neg]

lemma evalSum_oneSubTwo (A : WPoly n R) :
    evalSum (oneSubTwo A) = 1 - 2 * evalSum A := by
  rw [oneSubTwo, evalSum_add, evalSum_const, evalSum_scale]
  simp only [map_one, map_neg, map_ofNat]
  ring

lemma evalSum_mul (A B : WPoly n R) : evalSum (mul A B) = evalSum A * evalSum B := by
  induction A with
  | nil => simp [mul, evalSum]
  | cons hd tl ih =>
    simp only [mul, List.flatMap_cons, evalSum, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    have hmap : ∀ B' : WPoly n R,
        ((B'.map fun q => (hd.1 + q.1, hd.2 * q.2)).map Prod.snd).sum =
          hd.2 * (B'.map Prod.snd).sum := by
      intro B'
      induction B' with
      | nil => simp
      | cons b bs ihB =>
        simp only [List.map_cons, List.sum_cons] at ihB ⊢
        rw [ihB, mul_add]
    rw [hmap B, ih, add_mul]

lemma evalSum_gateW (op : Bool → Bool → Bool) (A B : WPoly n R) :
    evalSum (gateW op A B) = B2Formula.gatePoly op (evalSum A) (evalSum B) := by
  simp only [gateW, evalSum_add, evalSum_scale, evalSum_mul, evalSum_oneSub,
    B2Formula.gatePoly]
  have hb : ∀ b : Bool, MvPolynomial.C (bit R b) = bit (MvPolynomial (Fin n) R) b := by
    intro b; cases b <;> simp [bit]
  rw [hb, hb, hb, hb]
  ring

lemma eval_evalSum_smallSegW (s : Seg n) (x : Fin n → Bool) (z : Bool)
    (Bint BDelta BPhi U : WPoly n R)
    (hint : MvPolynomial.eval (fun i => bit R (x i)) (evalSum Bint) =
      bit R (evalS (segBuild s false) x))
    (hD : MvPolynomial.eval (fun i => bit R (x i)) (evalSum BDelta) =
      bit R (evalS (segDelta s) x))
    (hP : MvPolynomial.eval (fun i => bit R (x i)) (evalSum BPhi) =
      bit R (evalS (segPhi s) x))
    (hU : MvPolynomial.eval (fun i => bit R (x i)) (evalSum U) = bit R z) :
    MvPolynomial.eval (fun i => bit R (x i)) (evalSum (smallSegW Bint BDelta BPhi U)) =
      bit R (segEval s x z) := by
  have hfact := segEval_factorization s x
  rw [evalS_segBuild] at hint
  simp only [smallSegW, evalSum_add, evalSum_mul, evalSum_oneSubTwo,
    map_add, map_mul, map_sub, map_one, map_ofNat, hint, hD, hP, hU]
  cases hd : evalS (segDelta s) x
  · rw [hd] at hfact
    simp only [Bool.false_eq_true, ↓reduceIte] at hfact
    cases z
    · simp [bit]
    · rw [hfact]; simp [bit]
  · rw [hd] at hfact
    simp only [↓reduceIte] at hfact
    rcases hfact with ⟨h0, h1⟩
    cases z
    · rw [h0]; simp [bit]
    · rw [h0, h1]
      cases evalS (segPhi s) x <;> (simp [bit]; try ring)

/-! ### Pointwise weight domination and truncation exactness -/

/-- Every formal term in `A` has nonnegative weight and either vanishes at `x` or has formal
weight at most `Z`. -/
def DominatedBy (x : Fin n → Bool) (Z : ℝ) (A : WPoly n R) : Prop :=
  ∀ p ∈ A, 0 ≤ p.1 ∧ (MvPolynomial.eval (fun i => bit R (x i)) p.2 = 0 ∨ p.1 ≤ Z)

lemma DominatedBy.mono {x : Fin n → Bool} {Z Z' : ℝ} {A : WPoly n R}
    (h : DominatedBy x Z A) (hle : Z ≤ Z') : DominatedBy x Z' A := by
  intro p hp
  rcases h p hp with ⟨hw, h0 | hwZ⟩
  · exact ⟨hw, Or.inl h0⟩
  · exact ⟨hw, Or.inr (hwZ.trans hle)⟩

lemma dominatedBy_const (x : Fin n → Bool) (c : R) {Z : ℝ} (hZ : 0 ≤ Z) :
    DominatedBy x Z (const (n := n) c) := by
  intro p hp
  simp only [const, List.mem_singleton] at hp
  subst hp
  exact ⟨le_rfl, Or.inr hZ⟩

lemma dominatedBy_scale (x : Fin n → Bool) (c : R) {Z : ℝ} {A : WPoly n R}
    (hA : DominatedBy x Z A) : DominatedBy x Z (scale c A) := by
  intro p hp
  simp only [scale, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  rcases hA q hq with ⟨hw, h0 | hwZ⟩
  · refine ⟨hw, Or.inl ?_⟩
    simp [h0]
  · exact ⟨hw, Or.inr hwZ⟩

lemma dominatedBy_add {x : Fin n → Bool} {Z : ℝ} {A B : WPoly n R}
    (hA : DominatedBy x Z A) (hB : DominatedBy x Z B) :
    DominatedBy x Z (add A B) := by
  intro p hp
  simp only [add, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hA p hp
  · exact hB p hp

lemma dominatedBy_oneSub {x : Fin n → Bool} {Z : ℝ} {A : WPoly n R}
    (hZ : 0 ≤ Z) (hA : DominatedBy x Z A) : DominatedBy x Z (oneSub A) :=
  dominatedBy_add (dominatedBy_const x 1 hZ) (dominatedBy_scale x (-1) hA)

lemma dominatedBy_oneSubTwo {x : Fin n → Bool} {Z : ℝ} {A : WPoly n R}
    (hZ : 0 ≤ Z) (hA : DominatedBy x Z A) : DominatedBy x Z (oneSubTwo A) :=
  dominatedBy_add (dominatedBy_const x 1 hZ) (dominatedBy_scale x (-2) hA)

lemma dominatedBy_mul {x : Fin n → Bool} {ZA ZB : ℝ} {A B : WPoly n R}
    (hA : DominatedBy x ZA A) (hB : DominatedBy x ZB B) :
    DominatedBy x (ZA + ZB) (mul A B) := by
  intro r hr
  simp only [mul, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨p, hp, q, hq, rfl⟩
  rcases hA p hp with ⟨hwp, hp0 | hpZ⟩
  · rcases hB q hq with ⟨hwq, _⟩
    refine ⟨by linarith, Or.inl ?_⟩
    simp [hp0]
  · rcases hB q hq with ⟨hwq, hq0 | hqZ⟩
    · refine ⟨by linarith, Or.inl ?_⟩
      simp [hq0]
    · exact ⟨by linarith, Or.inr (by linarith)⟩

lemma dominatedBy_gateW (op : Bool → Bool → Bool) {x : Fin n → Bool} {ZA ZB : ℝ}
    (hZA : 0 ≤ ZA) (hZB : 0 ≤ ZB) {A B : WPoly n R}
    (hA : DominatedBy x ZA A) (hB : DominatedBy x ZB B) :
    DominatedBy x (ZA + ZB) (gateW op A B) := by
  have h1A := dominatedBy_oneSub hZA hA
  have h1B := dominatedBy_oneSub hZB hB
  refine dominatedBy_add ?_ (dominatedBy_scale x _ (dominatedBy_mul hA hB))
  refine dominatedBy_add ?_ (dominatedBy_scale x _ (dominatedBy_mul hA h1B))
  exact dominatedBy_add
    (dominatedBy_scale x _ (dominatedBy_mul h1A h1B))
    (dominatedBy_scale x _ (dominatedBy_mul h1A hB))

lemma dominatedBy_smallSegW {x : Fin n → Bool} {ab Zint ZD ZP ZU : ℝ}
    (hZint : 0 ≤ Zint) (hZD : 0 ≤ ZD) (hZP : 0 ≤ ZP) (hab : ab ≤ ZU)
    {Bint BDelta BPhi U : WPoly n R}
    (hint : DominatedBy x (ab + Zint) Bint)
    (hD : DominatedBy x ZD BDelta)
    (hP : DominatedBy x ZP BPhi)
    (hU : DominatedBy x ZU U) :
    DominatedBy x (Zint + ZD + ZP + ZU) (smallSegW Bint BDelta BPhi U) := by
  refine dominatedBy_add (hint.mono (by linarith)) ?_
  have hPU := dominatedBy_mul (dominatedBy_oneSubTwo hZP hP) hU
  have hDPU := dominatedBy_mul hD hPU
  exact hDPU.mono (by linarith)

/-- When `A` is dominated at `x` by `Z ≤ W`, truncating terms of weight `> W` drops only terms that
vanish at `x`. -/
lemma eval_trunc_eq_eval_evalSum {x : Fin n → Bool} {Z W : ℝ} {A : WPoly n R}
    (hdom : DominatedBy x Z A) (hZW : Z ≤ W) :
    MvPolynomial.eval (fun i => bit R (x i)) (trunc W A) =
      MvPolynomial.eval (fun i => bit R (x i)) (evalSum A) := by
  induction A with
  | nil => simp [trunc, evalSum]
  | cons hd tl ih =>
    have hhd := hdom hd List.mem_cons_self
    have htl : DominatedBy x Z tl := fun p hp => hdom p (List.mem_cons_of_mem hd hp)
    simp only [trunc, evalSum, List.filter_cons, List.map_cons, List.sum_cons, map_add]
    have ih' := ih htl
    dsimp only [trunc, evalSum] at ih'
    by_cases hw : hd.1 ≤ W
    · simp only [hw, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, map_add]
      rw [ih']
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hhd.2 with hzero | hleZ
      · rw [hzero, zero_add, ih']
      · exact False.elim (hw (hleZ.trans hZW))

/-! ### Degree scaling and truncated total-degree bound -/

/-- Every formal term `(w, p) ∈ A` has polynomial total degree at most `s · w`. -/
def DegBounded (s : ℝ) (A : WPoly n R) : Prop :=
  ∀ p ∈ A, (p.2.totalDegree : ℝ) ≤ s * p.1

lemma degBounded_const (c : R) (s : ℝ) : DegBounded s (const (n := n) c) := by
  intro p hp
  simp only [const, List.mem_singleton] at hp
  subst hp
  simp

lemma degBounded_scale (c : R) {s : ℝ} {A : WPoly n R} (hA : DegBounded s A) :
    DegBounded s (scale c A) := by
  intro p hp
  simp only [scale, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  have hdeg : (MvPolynomial.C c * q.2).totalDegree ≤ q.2.totalDegree := by
    refine (totalDegree_mul _ _).trans ?_
    simp
  exact le_trans (by exact_mod_cast hdeg) (hA q hq)

lemma degBounded_add {s : ℝ} {A B : WPoly n R}
    (hA : DegBounded s A) (hB : DegBounded s B) : DegBounded s (add A B) := by
  intro p hp
  simp only [add, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hA p hp
  · exact hB p hp

lemma degBounded_oneSub {s : ℝ} {A : WPoly n R} (hA : DegBounded s A) :
    DegBounded s (oneSub A) :=
  degBounded_add (degBounded_const 1 s) (degBounded_scale (-1) hA)

lemma degBounded_oneSubTwo {s : ℝ} {A : WPoly n R} (hA : DegBounded s A) :
    DegBounded s (oneSubTwo A) :=
  degBounded_add (degBounded_const 1 s) (degBounded_scale (-2) hA)

lemma degBounded_mul {s : ℝ} {A B : WPoly n R}
    (hA : DegBounded s A) (hB : DegBounded s B) : DegBounded s (mul A B) := by
  intro r hr
  simp only [mul, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨p, hp, q, hq, rfl⟩
  have hdeg : (p.2 * q.2).totalDegree ≤ p.2.totalDegree + q.2.totalDegree :=
    totalDegree_mul _ _
  calc ((p.2 * q.2).totalDegree : ℝ)
      ≤ (p.2.totalDegree : ℝ) + (q.2.totalDegree : ℝ) := by exact_mod_cast hdeg
    _ ≤ s * p.1 + s * q.1 := add_le_add (hA p hp) (hB q hq)
    _ = s * (p.1 + q.1) := by ring

lemma degBounded_gateW (op : Bool → Bool → Bool) {s : ℝ} {A B : WPoly n R}
    (hA : DegBounded s A) (hB : DegBounded s B) : DegBounded s (gateW op A B) := by
  have h1A := degBounded_oneSub hA
  have h1B := degBounded_oneSub hB
  refine degBounded_add ?_ (degBounded_scale _ (degBounded_mul hA hB))
  refine degBounded_add ?_ (degBounded_scale _ (degBounded_mul hA h1B))
  exact degBounded_add
    (degBounded_scale _ (degBounded_mul h1A h1B))
    (degBounded_scale _ (degBounded_mul h1A hB))

lemma degBounded_smallSegW {s : ℝ} {Bint BDelta BPhi U : WPoly n R}
    (hint : DegBounded s Bint) (hD : DegBounded s BDelta)
    (hP : DegBounded s BPhi) (hU : DegBounded s U) :
    DegBounded s (smallSegW Bint BDelta BPhi U) :=
  degBounded_add hint (degBounded_mul hD (degBounded_mul (degBounded_oneSubTwo hP) hU))

private lemma totalDegree_listSum_le (L : List (MvPolynomial (Fin n) R)) (D : ℕ)
    (hL : ∀ p ∈ L, p.totalDegree ≤ D) : L.sum.totalDegree ≤ D := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (hL hd List.mem_cons_self)
      (ih (fun p hp => hL p (List.mem_cons_of_mem hd hp))))

lemma totalDegree_trunc_le {s W : ℝ} (hs : 0 ≤ s) (hW : 0 ≤ W) {A : WPoly n R}
    (hA : DegBounded s A) :
    ((trunc W A).totalDegree : ℝ) ≤ s * W := by
  have hnat : (trunc W A).totalDegree ≤ ⌊s * W⌋₊ := by
    unfold trunc
    apply totalDegree_listSum_le
    intro poly hpoly
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hpoly
    rcases hpoly with ⟨⟨w, q⟩, ⟨hqA, hwW⟩, rfl⟩
    apply Nat.le_floor
    exact (hA (w, q) hqA).trans (mul_le_mul_of_nonneg_left hwW hs)
  exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (by positivity))

/-! ### Three-level `(P₁, P₃, P₅)` telescoping leaf polynomials and random charges -/

/-- Centered 3-level telescoping leaf `c + (P₁ - c) + (P₃ - P₁) + (P₅ - P₃)`. -/
noncomputable def centeredLeaf (a : ℝ) (c : Bool) (p1 p3 p5 : MvPolynomial (Fin n) R) :
    WPoly n R :=
  [(0, MvPolynomial.C (bit R c)),
   (a, p1 - MvPolynomial.C (bit R c)),
   (3 * a, p3 - p1),
   (5 * a, p5 - p3)]

/-- Uncentered 3-level telescoping intercept leaf `P₁ + (P₃ - P₁) + (P₅ - P₃)`. -/
noncomputable def interceptLeaf (a : ℝ) (p1 p3 p5 : MvPolynomial (Fin n) R) : WPoly n R :=
  [(a, p1), (3 * a, p3 - p1), (5 * a, p5 - p3)]

lemma evalSum_centeredLeaf (a : ℝ) (c : Bool) (p1 p3 p5 : MvPolynomial (Fin n) R) :
    evalSum (centeredLeaf a c p1 p3 p5) = p5 := by
  simp only [centeredLeaf, evalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

lemma evalSum_interceptLeaf (a : ℝ) (p1 p3 p5 : MvPolynomial (Fin n) R) :
    evalSum (interceptLeaf a p1 p3 p5) = p5 := by
  simp only [interceptLeaf, evalSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

lemma degBounded_centeredLeaf {s a : ℝ} (c : Bool)
    {p1 p3 p5 : MvPolynomial (Fin n) R}
    (hd1 : (p1.totalDegree : ℝ) ≤ s * a)
    (hd3 : (p3.totalDegree : ℝ) ≤ s * (3 * a))
    (hd5 : (p5.totalDegree : ℝ) ≤ s * (5 * a)) :
    DegBounded s (centeredLeaf a c p1 p3 p5) := by
  intro p hp
  simp only [centeredLeaf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp
  · have hsub : (p1 - MvPolynomial.C (bit R c)).totalDegree ≤ p1.totalDegree :=
      (totalDegree_sub _ _).trans (max_le le_rfl (by simp))
    exact le_trans (by exact_mod_cast hsub) hd1
  · have hsub : (p3 - p1).totalDegree ≤ max p3.totalDegree p1.totalDegree := totalDegree_sub _ _
    have hmax : ((max p3.totalDegree p1.totalDegree : ℕ) : ℝ) ≤ s * (3 * a) := by
      have hp10 : (0 : ℝ) ≤ p1.totalDegree := Nat.cast_nonneg _
      have hsa : 0 ≤ s * a := le_trans hp10 hd1
      rw [Nat.cast_max]
      exact max_le hd3 (by linarith)
    exact le_trans (by exact_mod_cast hsub) hmax
  · have hsub : (p5 - p3).totalDegree ≤ max p5.totalDegree p3.totalDegree := totalDegree_sub _ _
    have hmax : ((max p5.totalDegree p3.totalDegree : ℕ) : ℝ) ≤ s * (5 * a) := by
      have hp10 : (0 : ℝ) ≤ p1.totalDegree := Nat.cast_nonneg _
      have hsa : 0 ≤ s * a := le_trans hp10 hd1
      rw [Nat.cast_max]
      exact max_le hd5 (by linarith)
    exact le_trans (by exact_mod_cast hsub) hmax

lemma degBounded_interceptLeaf {s a : ℝ}
    {p1 p3 p5 : MvPolynomial (Fin n) R}
    (hd1 : (p1.totalDegree : ℝ) ≤ s * a)
    (hd3 : (p3.totalDegree : ℝ) ≤ s * (3 * a))
    (hd5 : (p5.totalDegree : ℝ) ≤ s * (5 * a)) :
    DegBounded s (interceptLeaf a p1 p3 p5) := by
  intro p hp
  simp only [interceptLeaf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact hd1
  · have hsub : (p3 - p1).totalDegree ≤ max p3.totalDegree p1.totalDegree := totalDegree_sub _ _
    have hsa : 0 ≤ s * a := le_trans (Nat.cast_nonneg _) hd1
    have hmax : ((max p3.totalDegree p1.totalDegree : ℕ) : ℝ) ≤ s * (3 * a) := by
      rw [Nat.cast_max]; exact max_le hd3 (by linarith)
    exact le_trans (by exact_mod_cast hsub) hmax
  · have hsub : (p5 - p3).totalDegree ≤ max p5.totalDegree p3.totalDegree := totalDegree_sub _ _
    have hsa : 0 ≤ s * a := le_trans (Nat.cast_nonneg _) hd1
    have hmax : ((max p5.totalDegree p3.totalDegree : ℕ) : ℝ) ≤ s * (5 * a) := by
      rw [Nat.cast_max]; exact max_le hd5 (by linarith)
    exact le_trans (by exact_mod_cast hsub) hmax

/-- Pointwise random charge of a non-intercept occurrence with floor `b0` (`0.144` for terminals,
`0` for nonterminals). -/
noncomputable def nonIntCharge (a b0 : ℝ) (y c : Bool) (v1 v3 : R) : ℝ :=
  if v3 ≠ bit R y then 5 * a
  else if v1 ≠ bit R y then 3 * a
  else if c != y then a
  else b0

/-- Extra random charge of an intercept occurrence beyond its base allowance `a` covered by an
unused descendant terminal. -/
noncomputable def intExtraCharge (a : ℝ) (y : Bool) (v1 v3 : R) : ℝ :=
  if v3 ≠ bit R y then 4 * a
  else if v1 ≠ bit R y then 2 * a
  else 0

lemma floor_le_nonIntCharge {a b0 : ℝ} (hb0 : 0 ≤ b0) (hba : b0 ≤ a)
    (y c : Bool) (v1 v3 : R) : b0 ≤ nonIntCharge a b0 y c v1 v3 := by
  unfold nonIntCharge
  split_ifs <;> linarith

lemma intExtraCharge_nonneg {a : ℝ} (ha : 0 ≤ a) (y : Bool) (v1 v3 : R) :
    0 ≤ intExtraCharge a y v1 v3 := by
  unfold intExtraCharge
  split_ifs <;> linarith

lemma dominatedBy_centeredLeaf {x : Fin n → Bool} {a b0 : ℝ} (hb0 : 0 ≤ b0) (hba : b0 ≤ a)
    (y c : Bool) {p1 p3 p5 : MvPolynomial (Fin n) R}
    (hp5 : MvPolynomial.eval (fun i => bit R (x i)) p5 = bit R y) :
    DominatedBy x
      (nonIntCharge a b0 y c
        (MvPolynomial.eval (fun i => bit R (x i)) p1)
        (MvPolynomial.eval (fun i => bit R (x i)) p3))
      (centeredLeaf a c p1 p3 p5) := by
  have ha : 0 ≤ a := hb0.trans hba
  set v1 := MvPolynomial.eval (fun i => bit R (x i)) p1
  set v3 := MvPolynomial.eval (fun i => bit R (x i)) p3
  have hZ0 : 0 ≤ nonIntCharge a b0 y c v1 v3 :=
    hb0.trans (floor_le_nonIntCharge hb0 hba y c v1 v3)
  intro p hp
  simp only [centeredLeaf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, Or.inr hZ0⟩
  · refine ⟨ha, ?_⟩
    by_cases hv3 : v3 ≠ bit R y
    · right; simp [nonIntCharge, hv3]; linarith
    · push Not at hv3
      by_cases hv1 : v1 ≠ bit R y
      · right; simp [nonIntCharge, hv3, hv1]; linarith
      · push Not at hv1
        by_cases hcy : (c != y) = true
        · right; simp [nonIntCharge, hv3, hv1, hcy]
        · left
          have hceq : c = y := by cases c <;> cases y <;> simp_all
          subst hceq
          simp [v1, hv1]
  · refine ⟨by linarith, ?_⟩
    by_cases hv3 : v3 ≠ bit R y
    · right; simp [nonIntCharge, hv3]; linarith
    · push Not at hv3
      by_cases hv1 : v1 ≠ bit R y
      · right; simp [nonIntCharge, hv3, hv1]
      · push Not at hv1
        left; simp [v1, v3, hv1, hv3]
  · refine ⟨by linarith, ?_⟩
    by_cases hv3 : v3 ≠ bit R y
    · right; simp [nonIntCharge, hv3]
    · push Not at hv3
      left; simp [v3, hv3, hp5]

lemma dominatedBy_interceptLeaf {x : Fin n → Bool} {a : ℝ} (ha : 0 ≤ a)
    (y : Bool) {p1 p3 p5 : MvPolynomial (Fin n) R}
    (hp5 : MvPolynomial.eval (fun i => bit R (x i)) p5 = bit R y) :
    DominatedBy x
      (a + intExtraCharge a y
        (MvPolynomial.eval (fun i => bit R (x i)) p1)
        (MvPolynomial.eval (fun i => bit R (x i)) p3))
      (interceptLeaf a p1 p3 p5) := by
  set v1 := MvPolynomial.eval (fun i => bit R (x i)) p1
  set v3 := MvPolynomial.eval (fun i => bit R (x i)) p3
  have hextra0 : 0 ≤ intExtraCharge a y v1 v3 := intExtraCharge_nonneg ha y v1 v3
  intro p hp
  simp only [interceptLeaf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨ha, Or.inr (by linarith)⟩
  · refine ⟨by linarith, ?_⟩
    by_cases hv3 : v3 ≠ bit R y
    · right; simp [intExtraCharge, hv3]; linarith
    · push Not at hv3
      by_cases hv1 : v1 ≠ bit R y
      · right; simp [intExtraCharge, hv3, hv1]; linarith
      · push Not at hv1
        left; simp [v1, v3, hv1, hv3]
  · refine ⟨by linarith, ?_⟩
    by_cases hv3 : v3 ≠ bit R y
    · right; simp [intExtraCharge, hv3]; linarith
    · push Not at hv3
      left; simp [v3, hv3, hp5]

end Ops

end WPoly

/-! ### Exponential-moment and rational inequalities for `θ = 14 / 15` -/

section Cert1415

lemma nat_le_two_mul_rpow_14_15 {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ 256) :
    (s : ℝ) ≤ 2 * (s : ℝ) ^ (14 / 15 : ℝ) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hpow : (s : ℝ) ^ (1 / 15 : ℝ) ≤ 2 := by
    have hle : (s : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by
      have : (s : ℝ) ≤ 256 := by exact_mod_cast hs
      norm_num; linarith
    calc (s : ℝ) ^ (1 / 15 : ℝ)
        ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (1 / 15 : ℝ) := Real.rpow_le_rpow hs0.le hle (by norm_num)
      _ = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
  calc (s : ℝ) = (s : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ = (s : ℝ) ^ ((1 / 15 : ℝ) + (14 / 15 : ℝ)) := by norm_num
    _ = (s : ℝ) ^ (1 / 15 : ℝ) * (s : ℝ) ^ (14 / 15 : ℝ) := Real.rpow_add hs0 _ _
    _ ≤ 2 * (s : ℝ) ^ (14 / 15 : ℝ) := by gcongr

lemma one_eighth_rpow_14_15_le : (1 / 8 : ℝ) ^ (14 / 15 : ℝ) ≤ 18 / 125 := by
  have h15 : ((1 / 8 : ℝ) ^ (14 / 15 : ℝ)) ^ (15 : ℕ) ≤ (18 / 125 : ℝ) ^ (15 : ℕ) := by
    rw [← Real.rpow_natCast ((1 / 8 : ℝ) ^ (14 / 15 : ℝ)), ← Real.rpow_mul (by norm_num)]
    rw [show (14 / 15 : ℝ) * ((15 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  by_contra hlt
  push Not at hlt
  have hgt : (18 / 125 : ℝ) ^ (15 : ℕ) < ((1 / 8 : ℝ) ^ (14 / 15 : ℝ)) ^ (15 : ℕ) :=
    pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
  linarith

lemma rpow_14_15_subadd {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    (x₁ + x₂) ^ (14 / 15 : ℝ) ≤ x₁ ^ (14 / 15 : ℝ) + x₂ ^ (14 / 15 : ℝ) := by
  by_cases h0 : x₁ + x₂ = 0
  · have h1 : x₁ = 0 := by linarith
    have h2 : x₂ = 0 := by linarith
    subst h1; subst h2; norm_num
  · have hpos : 0 < x₁ + x₂ := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    set t₁ := x₁ / (x₁ + x₂)
    set t₂ := x₂ / (x₁ + x₂)
    have ht₁0 : 0 ≤ t₁ := div_nonneg hx₁ hpos.le
    have ht₂0 : 0 ≤ t₂ := div_nonneg hx₂ hpos.le
    have ht₁1 : t₁ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have ht₂1 : t₂ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hp₁ : t₁ ≤ t₁ ^ (14 / 15 : ℝ) := by
      rcases eq_or_lt_of_le ht₁0 with heq | hgt
      · rw [← heq]; norm_num
      · calc t₁ = t₁ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ t₁ ^ (14 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hgt ht₁1 (by norm_num)
    have hp₂ : t₂ ≤ t₂ ^ (14 / 15 : ℝ) := by
      rcases eq_or_lt_of_le ht₂0 with heq | hgt
      · rw [← heq]; norm_num
      · calc t₂ = t₂ ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ t₂ ^ (14 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hgt ht₂1 (by norm_num)
    have hsum1 : (1 : ℝ) ≤ t₁ ^ (14 / 15 : ℝ) + t₂ ^ (14 / 15 : ℝ) := by
      have ht12 : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum1
      (Real.rpow_nonneg hpos.le (14 / 15 : ℝ))
    rw [one_mul, add_mul, ← Real.mul_rpow ht₁0 hpos.le, ← Real.mul_rpow ht₂0 hpos.le] at hmul
    have he1 : t₁ * (x₁ + x₂) = x₁ := div_mul_cancel₀ x₁ hpos.ne'
    have he2 : t₂ * (x₁ + x₂) = x₂ := div_mul_cancel₀ x₂ hpos.ne'
    rwa [he1, he2] at hmul

private lemma exp_le_cubic {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.exp w ≤ 1 + w + w ^ 2 / 2 + 2 / 9 * w ^ 3 := by
  have hb := Real.exp_bound' hw0 hw1 (n := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  push_cast at hb
  linarith

private lemma quad_le_exp {w : ℝ} (hw0 : 0 ≤ w) :
    1 + w + w ^ 2 / 2 ≤ Real.exp w := by
  have hb := Real.sum_le_exp_of_nonneg hw0 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
  push_cast at hb
  linarith

private lemma exp_le_pow8_cubic {z : ℝ} (hz0 : 0 ≤ z) (hz8 : z ≤ 8) :
    Real.exp z ≤ (1 + (z / 8) + (z / 8) ^ 2 / 2 + 2 / 9 * (z / 8) ^ 3) ^ (8 : ℕ) := by
  have h1 : Real.exp (z / 8) ≤ 1 + (z / 8) + (z / 8) ^ 2 / 2 + 2 / 9 * (z / 8) ^ 3 :=
    exp_le_cubic (by linarith) (by linarith)
  have hpow : (Real.exp (z / 8)) ^ (8 : ℕ) ≤
      (1 + (z / 8) + (z / 8) ^ 2 / 2 + 2 / 9 * (z / 8) ^ 3) ^ (8 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_nonneg _) h1 8
  rwa [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (z / 8) = z by norm_num; ring] at hpow

private lemma exp_neg_le_inv_pow8_quad {z : ℝ} (hz0 : z ≤ 0) :
    Real.exp z ≤ 1 / (1 + (-z / 8) + (-z / 8) ^ 2 / 2) ^ (8 : ℕ) := by
  have hw0 : 0 ≤ -z / 8 := by linarith
  have hq : 1 + (-z / 8) + (-z / 8) ^ 2 / 2 ≤ Real.exp (-z / 8) := quad_le_exp hw0
  have hq_pos : 0 < 1 + (-z / 8) + (-z / 8) ^ 2 / 2 := by positivity
  have hpow : (1 + (-z / 8) + (-z / 8) ^ 2 / 2) ^ (8 : ℕ) ≤ (Real.exp (-z / 8)) ^ (8 : ℕ) :=
    pow_le_pow_left₀ hq_pos.le hq 8
  rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (-z / 8) = -z by norm_num; ring] at hpow
  rw [le_div_iff₀ (pow_pos hq_pos 8)]
  calc Real.exp z * (1 + (-z / 8) + (-z / 8) ^ 2 / 2) ^ (8 : ℕ)
      ≤ Real.exp z * Real.exp (-z) := by gcongr
    _ = Real.exp (z + (-z)) := (Real.exp_add z (-z)).symm
    _ = 1 := by simp

/-- Intercept extra-charge MGF bound for `0 ≤ a ≤ 18 / 125 = 0.144`. -/
lemma intercept_mgf_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 18 / 125) :
    1 + (1 / 1024 : ℝ) * (Real.exp (2 * (3 / 5) * a) - 1) +
      (3 * (1 / 1024) ^ 2 : ℝ) * (Real.exp (4 * (3 / 5) * a) - 1) ≤
      Real.exp ((3 / 5) * (22 / 10000) * a) := by
  have hc2 := exp_le_cubic (w := 2 * (3 / 5) * a) (by linarith) (by linarith)
  have hc4 := exp_le_cubic (w := 4 * (3 / 5) * a) (by linarith) (by linarith)
  set z2 : ℝ := 2 * (3 / 5) * (18 / 125)
  set z4 : ℝ := 4 * (3 / 5) * (18 / 125)
  have hb2 : Real.exp (2 * (3 / 5) * a) - 1 ≤
      (2 * (3 / 5) * a) * (1 + z2 / 2 + 2 / 9 * z2 ^ 2) := by
    have h1 : (2 * (3 / 5) * a) / 2 ≤ z2 / 2 := by dsimp [z2]; linarith
    have h2 : (2 * (3 / 5) * a) ^ 2 ≤ z2 ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by dsimp [z2]; linarith) 2
    have hmul : (2 * (3 / 5) * a) * (1 + (2 * (3 / 5) * a) / 2 + 2 / 9 * (2 * (3 / 5) * a) ^ 2) ≤
        (2 * (3 / 5) * a) * (1 + z2 / 2 + 2 / 9 * z2 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hb4 : Real.exp (4 * (3 / 5) * a) - 1 ≤
      (4 * (3 / 5) * a) * (1 + z4 / 2 + 2 / 9 * z4 ^ 2) := by
    have h1 : (4 * (3 / 5) * a) / 2 ≤ z4 / 2 := by dsimp [z4]; linarith
    have h2 : (4 * (3 / 5) * a) ^ 2 ≤ z4 ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by dsimp [z4]; linarith) 2
    have hmul : (4 * (3 / 5) * a) * (1 + (4 * (3 / 5) * a) / 2 + 2 / 9 * (4 * (3 / 5) * a) ^ 2) ≤
        (4 * (3 / 5) * a) * (1 + z4 / 2 + 2 / 9 * z4 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hlin : (1 / 1024 : ℝ) * (Real.exp (2 * (3 / 5) * a) - 1) +
      (3 * (1 / 1024) ^ 2 : ℝ) * (Real.exp (4 * (3 / 5) * a) - 1) ≤
      (3 / 5) * (22 / 10000) * a := by
    have hnum : (1 / 1024 : ℝ) * (2 * (3 / 5)) * (1 + z2 / 2 + 2 / 9 * z2 ^ 2) +
        (3 * (1 / 1024) ^ 2 : ℝ) * (4 * (3 / 5)) * (1 + z4 / 2 + 2 / 9 * z4 ^ 2) ≤
        (3 / 5) * (22 / 10000) := by
      dsimp [z2, z4]; norm_num
    nlinarith
  exact (by linarith : _ ≤ (3 / 5) * (22 / 10000) * a + 1).trans (Real.add_one_le_exp _)

private lemma exp_sub_one_le_lin_quad {c a : ℝ} (hc0 : 0 ≤ c) (hc4 : c ≤ 4)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (c * a) - 1 ≤
      c * a + ((1 + (c / 4) + (c / 4) ^ 2 / 2 + 2 / 9 * (c / 4) ^ 3) ^ (4 : ℕ) - 1 - c) * a ^ 2 := by
  set w := c * a / 4
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := by dsimp [w]; nlinarith
  have h1 := exp_le_cubic hw0 hw1
  have hpow : (Real.exp w) ^ (4 : ℕ) ≤ (1 + w + w ^ 2 / 2 + 2 / 9 * w ^ 3) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_nonneg _) h1 4
  rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * w = c * a by dsimp [w]; ring] at hpow
  -- Expand `(1 + c*a/4 + ...)^4 - 1 - c*a` and note every power `a^k` (`2 ≤ k ≤ 12`) satisfies `a^k ≤ a^2`
  have ha_pow : ∀ k : ℕ, 2 ≤ k → a ^ k ≤ a ^ 2 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      calc a ^ (k + 1) = a ^ k * a := pow_succ a k
        _ ≤ a ^ k * 1 := mul_le_mul_of_nonneg_left ha1 (pow_nonneg ha0 k)
        _ = a ^ k := mul_one _
        _ ≤ a ^ 2 := ih
  have ha2 := ha_pow 2 (by omega)
  have ha3 := ha_pow 3 (by omega)
  have ha4 := ha_pow 4 (by omega)
  have ha5 := ha_pow 5 (by omega)
  have ha6 := ha_pow 6 (by omega)
  have ha7 := ha_pow 7 (by omega)
  have ha8 := ha_pow 8 (by omega)
  have ha9 := ha_pow 9 (by omega)
  have ha10 := ha_pow 10 (by omega)
  have ha11 := ha_pow 11 (by omega)
  have ha12 := ha_pow 12 (by omega)
  have hc2 : 0 ≤ c ^ 2 := by positivity
  have hc3 : 0 ≤ c ^ 3 := by positivity
  have hc4p : 0 ≤ c ^ 4 := by positivity
  have hc5 : 0 ≤ c ^ 5 := by positivity
  have hc6 : 0 ≤ c ^ 6 := by positivity
  have hc7 : 0 ≤ c ^ 7 := by positivity
  have hc8 : 0 ≤ c ^ 8 := by positivity
  have hc9 : 0 ≤ c ^ 9 := by positivity
  have hc10 : 0 ≤ c ^ 10 := by positivity
  have hc11 : 0 ≤ c ^ 11 := by positivity
  have hc12 : 0 ≤ c ^ 12 := by positivity
  have hdiff :
      ((1 + (c / 4) + (c / 4) ^ 2 / 2 + 2 / 9 * (c / 4) ^ 3) ^ (4 : ℕ) - 1 - c) * a ^ 2 -
      ((1 + w + w ^ 2 / 2 + 2 / 9 * w ^ 3) ^ (4 : ℕ) - 1 - c * a) =
      (49 / 288) * c ^ 3 * (a ^ 2 - a ^ 3) +
      (67 / 1536) * c ^ 4 * (a ^ 2 - a ^ 4) +
      (9 / 1024) * c ^ 5 * (a ^ 2 - a ^ 5) +
      (79 / 55296) * c ^ 6 * (a ^ 2 - a ^ 6) +
      (167 / 884736) * c ^ 7 * (a ^ 2 - a ^ 7) +
      (571 / 28311552) * c ^ 8 * (a ^ 2 - a ^ 8) +
      (329 / 191102976) * c ^ 9 * (a ^ 2 - a ^ 9) +
      (43 / 382205952) * c ^ 10 * (a ^ 2 - a ^ 10) +
      (1 / 191102976) * c ^ 11 * (a ^ 2 - a ^ 11) +
      (1 / 6879707136) * c ^ 12 * (a ^ 2 - a ^ 12) := by
    dsimp [w]
    ring
  have hd0 : 0 ≤
      ((1 + (c / 4) + (c / 4) ^ 2 / 2 + 2 / 9 * (c / 4) ^ 3) ^ (4 : ℕ) - 1 - c) * a ^ 2 -
      ((1 + w + w ^ 2 / 2 + 2 / 9 * w ^ 3) ^ (4 : ℕ) - 1 - c * a) := by
    rw [hdiff]
    have t3 : 0 ≤ c ^ 3 * (a ^ 2 - a ^ 3) := mul_nonneg hc3 (by linarith)
    have t4 : 0 ≤ c ^ 4 * (a ^ 2 - a ^ 4) := mul_nonneg hc4p (by linarith)
    have t5 : 0 ≤ c ^ 5 * (a ^ 2 - a ^ 5) := mul_nonneg hc5 (by linarith)
    have t6 : 0 ≤ c ^ 6 * (a ^ 2 - a ^ 6) := mul_nonneg hc6 (by linarith)
    have t7 : 0 ≤ c ^ 7 * (a ^ 2 - a ^ 7) := mul_nonneg hc7 (by linarith)
    have t8 : 0 ≤ c ^ 8 * (a ^ 2 - a ^ 8) := mul_nonneg hc8 (by linarith)
    have t9 : 0 ≤ c ^ 9 * (a ^ 2 - a ^ 9) := mul_nonneg hc9 (by linarith)
    have t10 : 0 ≤ c ^ 10 * (a ^ 2 - a ^ 10) := mul_nonneg hc10 (by linarith)
    have t11 : 0 ≤ c ^ 11 * (a ^ 2 - a ^ 11) := mul_nonneg hc11 (by linarith)
    have t12 : 0 ≤ c ^ 12 * (a ^ 2 - a ^ 12) := mul_nonneg hc12 (by linarith)
    linarith
  linarith

private lemma box_nonterm_check {y a b : ℝ} (ha0 : 0 ≤ a) (hay : a ≤ y) (hyb : y ≤ b)
    (hub : b ^ (14 : ℕ) * (5053 - 6000 * a + 810 * b ^ (14 : ℕ)) ≤ 13) :
    0 ≤ 13 - 5053 * y ^ (14 : ℕ) + 6000 * y ^ (15 : ℕ) - 810 * y ^ (28 : ℕ) := by
  have hy0 : 0 ≤ y := ha0.trans hay
  have hy14_0 : 0 ≤ y ^ (14 : ℕ) := pow_nonneg hy0 14
  have hy14_le : y ^ (14 : ℕ) ≤ b ^ (14 : ℕ) := pow_le_pow_left₀ hy0 hyb 14
  have hfac : 5053 * y ^ (14 : ℕ) - 6000 * y ^ (15 : ℕ) + 810 * y ^ (28 : ℕ) =
      y ^ (14 : ℕ) * (5053 - 6000 * y + 810 * y ^ (14 : ℕ)) := by ring
  have hinner : 5053 - 6000 * y + 810 * y ^ (14 : ℕ) ≤
      5053 - 6000 * a + 810 * b ^ (14 : ℕ) := by linarith
  by_cases hpos : 0 ≤ 5053 - 6000 * y + 810 * y ^ (14 : ℕ)
  · have hmul : y ^ (14 : ℕ) * (5053 - 6000 * y + 810 * y ^ (14 : ℕ)) ≤
        b ^ (14 : ℕ) * (5053 - 6000 * a + 810 * b ^ (14 : ℕ)) :=
      mul_le_mul hy14_le hinner hpos (pow_nonneg (hy0.trans hyb) 14)
    linarith
  · have hneg : y ^ (14 : ℕ) * (5053 - 6000 * y + 810 * y ^ (14 : ℕ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hy14_0 (le_of_not_ge hpos)
    linarith

private lemma poly_nonterm_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ 13 - 5053 * y ^ (14 : ℕ) + 6000 * y ^ (15 : ℕ) - 810 * y ^ (28 : ℕ) := by
  by_cases h0 : y ≤ 39 / 50
  · set c : ℝ := 35371 / 45000
    set z : ℝ := y / c
    have hz0 : 0 ≤ z := by dsimp [z, c]; positivity
    have hid : 14 * z ^ (15 : ℕ) + 1 - 15 * z ^ (14 : ℕ) =
        (z - 1) ^ 2 * (14 * z ^ 13 + 13 * z ^ 12 + 12 * z ^ 11 + 11 * z ^ 10 + 10 * z ^ 9 +
          9 * z ^ 8 + 8 * z ^ 7 + 7 * z ^ 6 + 6 * z ^ 5 + 5 * z ^ 4 + 4 * z ^ 3 +
          3 * z ^ 2 + 2 * z + 1) := by ring
    have hz_pos : 0 ≤ 14 * z ^ (15 : ℕ) + 1 - 15 * z ^ (14 : ℕ) := by rw [hid]; positivity
    have hmul := mul_le_mul_of_nonneg_left hz_pos (show 0 ≤ (6000 / 14 : ℝ) * c ^ (15 : ℕ) by dsimp [c]; positivity)
    have heq : ((6000 / 14 : ℝ) * c ^ (15 : ℕ)) * (14 * z ^ (15 : ℕ) + 1 - 15 * z ^ (14 : ℕ)) =
        6000 * y ^ (15 : ℕ) + (6000 / 14 : ℝ) * c ^ (15 : ℕ) - 5053 * y ^ (14 : ℕ) := by
      dsimp [z, c]; ring
    have hy28 : y ^ (28 : ℕ) ≤ (39 / 50 : ℝ) ^ (28 : ℕ) := pow_le_pow_left₀ hy0 h0 28
    have hnum : (6000 / 14 : ℝ) * c ^ (15 : ℕ) + 810 * (39 / 50 : ℝ) ^ (28 : ℕ) ≤ 13 := by
      dsimp [c]; norm_num
    linarith

  · push Not at h0
    by_cases h1 : y ≤ (313 / 400 : ℝ)
    · exact box_nonterm_check (by norm_num) (le_of_lt h0) h1 (by norm_num)
    · push Not at h1
      by_cases h2 : y ≤ (1569 / 2000 : ℝ)
      · exact box_nonterm_check (by norm_num) (le_of_lt h1) h2 (by norm_num)
      · push Not at h2
        by_cases h3 : y ≤ (1573 / 2000 : ℝ)
        · exact box_nonterm_check (by norm_num) (le_of_lt h2) h3 (by norm_num)
        · push Not at h3
          by_cases h4 : y ≤ (197 / 250 : ℝ)
          · exact box_nonterm_check (by norm_num) (le_of_lt h3) h4 (by norm_num)
          · push Not at h4
            by_cases h5 : y ≤ (1579 / 2000 : ℝ)
            · exact box_nonterm_check (by norm_num) (le_of_lt h4) h5 (by norm_num)
            · push Not at h5
              by_cases h6 : y ≤ (1581 / 2000 : ℝ)
              · exact box_nonterm_check (by norm_num) (le_of_lt h5) h6 (by norm_num)
              · push Not at h6
                by_cases h7 : y ≤ (1583 / 2000 : ℝ)
                · exact box_nonterm_check (by norm_num) (le_of_lt h6) h7 (by norm_num)
                · push Not at h7
                  by_cases h8 : y ≤ (317 / 400 : ℝ)
                  · exact box_nonterm_check (by norm_num) (le_of_lt h7) h8 (by norm_num)
                  · push Not at h8
                    by_cases h9 : y ≤ (1587 / 2000 : ℝ)
                    · exact box_nonterm_check (by norm_num) (le_of_lt h8) h9 (by norm_num)
                    · push Not at h9
                      by_cases h10 : y ≤ (1589 / 2000 : ℝ)
                      · exact box_nonterm_check (by norm_num) (le_of_lt h9) h10 (by norm_num)
                      · push Not at h10
                        by_cases h11 : y ≤ (1591 / 2000 : ℝ)
                        · exact box_nonterm_check (by norm_num) (le_of_lt h10) h11 (by norm_num)
                        · push Not at h11
                          by_cases h12 : y ≤ (1593 / 2000 : ℝ)
                          · exact box_nonterm_check (by norm_num) (le_of_lt h11) h12 (by norm_num)
                          · push Not at h12
                            by_cases h13 : y ≤ (319 / 400 : ℝ)
                            · exact box_nonterm_check (by norm_num) (le_of_lt h12) h13 (by norm_num)
                            · push Not at h13
                              by_cases h14 : y ≤ (1597 / 2000 : ℝ)
                              · exact box_nonterm_check (by norm_num) (le_of_lt h13) h14 (by norm_num)
                              · push Not at h14
                                by_cases h15 : y ≤ (1599 / 2000 : ℝ)
                                · exact box_nonterm_check (by norm_num) (le_of_lt h14) h15 (by norm_num)
                                · push Not at h15
                                  by_cases h16 : y ≤ (1601 / 2000 : ℝ)
                                  · exact box_nonterm_check (by norm_num) (le_of_lt h15) h16 (by norm_num)
                                  · push Not at h16
                                    by_cases h17 : y ≤ (1603 / 2000 : ℝ)
                                    · exact box_nonterm_check (by norm_num) (le_of_lt h16) h17 (by norm_num)
                                    · push Not at h17
                                      by_cases h18 : y ≤ (321 / 400 : ℝ)
                                      · exact box_nonterm_check (by norm_num) (le_of_lt h17) h18 (by norm_num)
                                      · push Not at h18
                                        by_cases h19 : y ≤ (1607 / 2000 : ℝ)
                                        · exact box_nonterm_check (by norm_num) (le_of_lt h18) h19 (by norm_num)
                                        · push Not at h19
                                          by_cases h20 : y ≤ (161 / 200 : ℝ)
                                          · exact box_nonterm_check (by norm_num) (le_of_lt h19) h20 (by norm_num)
                                          · push Not at h20
                                            by_cases h21 : y ≤ (1613 / 2000 : ℝ)
                                            · exact box_nonterm_check (by norm_num) (le_of_lt h20) h21 (by norm_num)
                                            · push Not at h21
                                              by_cases h22 : y ≤ (101 / 125 : ℝ)
                                              · exact box_nonterm_check (by norm_num) (le_of_lt h21) h22 (by norm_num)
                                              · push Not at h22
                                                by_cases h23 : y ≤ (81 / 100 : ℝ)
                                                · exact box_nonterm_check (by norm_num) (le_of_lt h22) h23 (by norm_num)
                                                · push Not at h23
                                                  by_cases h24 : y ≤ (13 / 16 : ℝ)
                                                  · exact box_nonterm_check (by norm_num) (le_of_lt h23) h24 (by norm_num)
                                                  · push Not at h24
                                                    by_cases h25 : y ≤ (1631 / 2000 : ℝ)
                                                    · exact box_nonterm_check (by norm_num) (le_of_lt h24) h25 (by norm_num)
                                                    · push Not at h25
                                                      by_cases h26 : y ≤ (1639 / 2000 : ℝ)
                                                      · exact box_nonterm_check (by norm_num) (le_of_lt h25) h26 (by norm_num)
                                                      · push Not at h26
                                                        by_cases h27 : y ≤ (33 / 40 : ℝ)
                                                        · exact box_nonterm_check (by norm_num) (le_of_lt h26) h27 (by norm_num)
                                                        · push Not at h27
                                                          by_cases h28 : y ≤ (1667 / 2000 : ℝ)
                                                          · exact box_nonterm_check (by norm_num) (le_of_lt h27) h28 (by norm_num)
                                                          · push Not at h28
                                                            by_cases h29 : y ≤ (847 / 1000 : ℝ)
                                                            · exact box_nonterm_check (by norm_num) (le_of_lt h28) h29 (by norm_num)
                                                            · push Not at h29
                                                              by_cases h30 : y ≤ (1743 / 2000 : ℝ)
                                                              · exact box_nonterm_check (by norm_num) (le_of_lt h29) h30 (by norm_num)
                                                              · push Not at h30
                                                                by_cases h31 : y ≤ (114 / 125 : ℝ)
                                                                · exact box_nonterm_check (by norm_num) (le_of_lt h30) h31 (by norm_num)
                                                                · push Not at h31
                                                                  by_cases h32 : y ≤ (383 / 400 : ℝ)
                                                                  · exact box_nonterm_check (by norm_num) (le_of_lt h31) h32 (by norm_num)
                                                                  · push Not at h32
                                                                    by_cases h33 : y ≤ (99 / 100 : ℝ)
                                                                    · exact box_nonterm_check (by norm_num) (le_of_lt h32) h33 (by norm_num)
                                                                    · push Not at h33
                                                                      exact box_nonterm_check (by norm_num) (le_of_lt h33) hy1 (by norm_num)

/-- Nonterminal occurrence MGF bound (absorbing the `0.0022 a` intercept allowance) for
`0 ≤ x ≤ 1`. -/
lemma nonterm_mgf_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let a := x ^ (14 / 15 : ℝ)
    (1 - (1 / 1024 : ℝ) - 3 * (1 / 1024 : ℝ) ^ 2) * ((Real.exp ((3 / 5) * a) + 1) / 2) +
      (1 / 1024 : ℝ) * Real.exp (3 * (3 / 5) * a) +
      3 * (1 / 1024 : ℝ) ^ 2 * Real.exp (5 * (3 / 5) * a) ≤
      Real.exp ((3 / 5) * ((3 / 5) * x + 13 / 10000 - (22 / 10000) * a)) := by
  intro a
  have ha0 : 0 ≤ a := Real.rpow_nonneg hx0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one hx0 hx1 (by norm_num)
  -- Two-point Hoeffding bound on `{0, a}`: `(exp(u a) + 1) / 2 ≤ exp(u a / 2 + u² a² / 8)`
  have hM0_ge1 : 1 ≤ (Real.exp ((3 / 5) * a) + 1) / 2 := by
    have : 1 ≤ Real.exp ((3 / 5) * a) := Real.one_le_exp (by positivity)
    linarith
  have hM0_le : (Real.exp ((3 / 5) * a) + 1) / 2 ≤
      Real.exp ((3 / 5) * (a / 2) + (3 / 5) ^ 2 * a ^ 2 / 8) := by
    have hh := hoeffding_one (A := Bool) (fun b => if b then a else 0) a
      (fun b => by cases b <;> simp [ha0]) (3 / 5)
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, Bool.false_eq_true,
      not_false_eq_true, Finset.sum_insert, ↓reduceIte, Finset.sum_singleton, mul_zero,
      Real.exp_zero, add_zero, Fintype.card_bool, Nat.cast_ofNat] at hh
    linarith
  set p : ℝ := 1 / 1024
  set v : ℝ := 3 * (1 / 1024 : ℝ) ^ 2
  set M0 : ℝ := (Real.exp ((3 / 5) * a) + 1) / 2
  have hprod : (1 - p - v) * M0 + p * Real.exp (3 * (3 / 5) * a) + v * Real.exp (5 * (3 / 5) * a) ≤
      M0 * (1 + p * (Real.exp (3 * (3 / 5) * a) - 1) + v * (Real.exp (5 * (3 / 5) * a) - 1)) := by
    have he3 : 0 ≤ Real.exp (3 * (3 / 5) * a) - 1 := by
      linarith [Real.one_le_exp (show 0 ≤ 3 * (3 / 5) * a by positivity)]
    have he5 : 0 ≤ Real.exp (5 * (3 / 5) * a) - 1 := by
      linarith [Real.one_le_exp (show 0 ≤ 5 * (3 / 5) * a by positivity)]
    have hp0 : 0 ≤ p := by dsimp [p]; norm_num
    have hv0 : 0 ≤ v := by dsimp [v]; norm_num
    nlinarith
  have hq3 := exp_sub_one_le_lin_quad (c := 3 * (3 / 5)) (by norm_num) (by norm_num) ha0 ha1
  have hq5 := exp_sub_one_le_lin_quad (c := 5 * (3 / 5)) (by norm_num) (by norm_num) ha0 ha1
  have hpert : 1 + p * (Real.exp (3 * (3 / 5) * a) - 1) + v * (Real.exp (5 * (3 / 5) * a) - 1) ≤
      Real.exp ((3 / 5) * (((5053 / 10000) - (1 / 2) - (22 / 10000)) * a +
        ((810 / 10000) - (3 / 5) / 8) * a ^ 2)) := by
    have hcoeff : p * (Real.exp (3 * (3 / 5) * a) - 1) + v * (Real.exp (5 * (3 / 5) * a) - 1) ≤
        (3 / 5) * (((5053 / 10000) - (1 / 2) - (22 / 10000)) * a +
          ((810 / 10000) - (3 / 5) / 8) * a ^ 2) := by
      have hc1 : p * (3 * (3 / 5)) + v * (5 * (3 / 5)) ≤
          (3 / 5) * ((5053 / 10000) - (1 / 2) - (22 / 10000)) := by
        dsimp [p, v]; norm_num
      have hc2 : p * ((1 + (3 * (3 / 5) / 4) + (3 * (3 / 5) / 4) ^ 2 / 2 +
            2 / 9 * (3 * (3 / 5) / 4) ^ 3) ^ (4 : ℕ) - 1 - 3 * (3 / 5)) +
          v * ((1 + (5 * (3 / 5) / 4) + (5 * (3 / 5) / 4) ^ 2 / 2 +
            2 / 9 * (5 * (3 / 5) / 4) ^ 3) ^ (4 : ℕ) - 1 - 5 * (3 / 5)) ≤
          (3 / 5) * ((810 / 10000) - (3 / 5) / 8) := by
        dsimp [p, v]; norm_num
      have ha20 : 0 ≤ a ^ 2 := sq_nonneg a
      have hp0 : 0 ≤ p := by dsimp [p]; norm_num
      have hv0 : 0 ≤ v := by dsimp [v]; norm_num
      nlinarith
    calc 1 + p * (Real.exp (3 * (3 / 5) * a) - 1) + v * (Real.exp (5 * (3 / 5) * a) - 1)
        ≤ (3 / 5) * (((5053 / 10000) - (1 / 2) - (22 / 10000)) * a +
            ((810 / 10000) - (3 / 5) / 8) * a ^ 2) + 1 := by linarith
      _ ≤ Real.exp ((3 / 5) * (((5053 / 10000) - (1 / 2) - (22 / 10000)) * a +
            ((810 / 10000) - (3 / 5) / 8) * a ^ 2)) := Real.add_one_le_exp _
  set y : ℝ := x ^ (1 / 15 : ℝ)
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy1 : y ≤ 1 := Real.rpow_le_one hx0 hx1 (by norm_num)
  have hy14 : y ^ (14 : ℕ) = a := by
    dsimp [y, a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hy15 : y ^ (15 : ℕ) = x := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hy28 : y ^ (28 : ℕ) = a ^ 2 := by
    rw [show (28 : ℕ) = 14 * 2 by omega, pow_mul, hy14]
  have hpoly := poly_nonterm_nonneg hy0 hy1
  rw [hy14, hy15, hy28] at hpoly
  calc (1 - p - v) * M0 + p * Real.exp (3 * (3 / 5) * a) + v * Real.exp (5 * (3 / 5) * a)
      ≤ M0 * (1 + p * (Real.exp (3 * (3 / 5) * a) - 1) + v * (Real.exp (5 * (3 / 5) * a) - 1)) :=
        hprod
    _ ≤ Real.exp ((3 / 5) * (a / 2) + (3 / 5) ^ 2 * a ^ 2 / 8) *
        Real.exp ((3 / 5) * (((5053 / 10000) - (1 / 2) - (22 / 10000)) * a +
          ((810 / 10000) - (3 / 5) / 8) * a ^ 2)) := by
        have hM0_0 : 0 ≤ M0 := by linarith
        have hpert0 : 0 ≤ 1 + p * (Real.exp (3 * (3 / 5) * a) - 1) +
            v * (Real.exp (5 * (3 / 5) * a) - 1) := by
          have : 1 ≤ Real.exp (3 * (3 / 5) * a) := Real.one_le_exp (by positivity)
          have : 1 ≤ Real.exp (5 * (3 / 5) * a) := Real.one_le_exp (by positivity)
          have : 0 ≤ p := by dsimp [p]; norm_num
          have : 0 ≤ v := by dsimp [v]; norm_num
          nlinarith
        exact mul_le_mul hM0_le hpert hpert0 (Real.exp_nonneg _)
    _ = Real.exp (((3 / 5) * (a / 2) + (3 / 5) ^ 2 * a ^ 2 / 8) +
        (3 / 5) * (((5053 / 10000) - (1 / 2) - (22 / 10000)) * a +
          ((810 / 10000) - (3 / 5) / 8) * a ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((3 / 5) * ((3 / 5) * x + 13 / 10000 - (22 / 10000) * a)) := by
        apply Real.exp_le_exp.mpr
        linarith

private lemma rpow_14_15_le_tangent {x : ℝ} (hx0 : 0 ≤ x) :
    x ^ (14 / 15 : ℝ) ≤ (9033 / 10000) * x + 1056 / 10000 := by
  set q : ℝ := 31 / 30
  set y : ℝ := x ^ (1 / 15 : ℝ) / q
  have hy0 : 0 ≤ y := by dsimp [y, q]; positivity
  have hy_id : 14 * y ^ (15 : ℕ) + 1 - 15 * y ^ (14 : ℕ) =
      (y - 1) ^ 2 * (14 * y ^ 13 + 13 * y ^ 12 + 12 * y ^ 11 + 11 * y ^ 10 + 10 * y ^ 9 +
        9 * y ^ 8 + 8 * y ^ 7 + 7 * y ^ 6 + 6 * y ^ 5 + 5 * y ^ 4 + 4 * y ^ 3 +
        3 * y ^ 2 + 2 * y + 1) := by ring
  have hy_pos : 0 ≤ 14 * y ^ (15 : ℕ) + 1 - 15 * y ^ (14 : ℕ) := by
    rw [hy_id]; positivity
  have hy15 : y ^ (15 : ℕ) = x / q ^ (15 : ℕ) := by
    dsimp [y]
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hy14 : y ^ (14 : ℕ) = x ^ (14 / 15 : ℝ) / q ^ (14 : ℕ) := by
    dsimp [y]
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  rw [hy15, hy14] at hy_pos
  have hq14 : (0 : ℝ) < q ^ (14 : ℕ) := by dsimp [q]; positivity
  have hexact : x ^ (14 / 15 : ℝ) ≤ (14 / (15 * q)) * x + q ^ (14 : ℕ) / 15 := by
    have hmul := mul_le_mul_of_nonneg_left hy_pos (show 0 ≤ q ^ (14 : ℕ) / 15 by positivity)
    have heq : (q ^ (14 : ℕ) / 15) *
        (14 * (x / q ^ (15 : ℕ)) + 1 - 15 * (x ^ (14 / 15 : ℝ) / q ^ (14 : ℕ))) =
        ((14 / (15 * q)) * x + q ^ (14 : ℕ) / 15) - x ^ (14 / 15 : ℝ) := by
      dsimp [q]; ring
    linarith
  have hc1 : (14 : ℝ) / (15 * q) ≤ 9033 / 10000 := by dsimp [q]; norm_num
  have hc2 : q ^ (14 : ℕ) / 15 ≤ 1056 / 10000 := by dsimp [q]; norm_num
  nlinarith

/-- Terminal occurrence MGF bound for `1 ≤ x ≤ 2` with terminal match floor `b₀ = 18 / 125`. -/
lemma terminal_mgf_le {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    let a := x ^ (14 / 15 : ℝ)
    (1 - (1 / 1024 : ℝ) - 3 * (1 / 1024 : ℝ) ^ 2) *
        ((Real.exp ((3 / 5) * a) + Real.exp ((3 / 5) * (18 / 125))) / 2) +
      (1 / 1024 : ℝ) * Real.exp (3 * (3 / 5) * a) +
      3 * (1 / 1024 : ℝ) ^ 2 * Real.exp (5 * (3 / 5) * a) ≤
      Real.exp ((3 / 5) * (639 / 1000) * x) := by
  intro a
  have ha_ub : a ≤ (9033 / 10000) * x + 1056 / 10000 := rpow_14_15_le_tangent (by linarith)
  set L : ℝ → ℝ := fun z => (9033 / 10000) * z + 1056 / 10000
  set sh : ℝ → ℝ := fun z => (3 / 5) * (639 / 1000) * z
  set p : ℝ := 1 / 1024
  set v : ℝ := 3 * (1 / 1024 : ℝ) ^ 2
  have hcpv : 0 ≤ (1 - p - v) / 2 := by dsimp [p, v]; norm_num
  have hp0 : 0 ≤ p := by dsimp [p]; norm_num
  have hv0 : 0 ≤ v := by dsimp [v]; norm_num
  -- Divide by `exp(sh x) > 0` and apply monotonicity `a ≤ L x` + convexity of `exp` on `[1, 2]`
  rw [← div_le_one (Real.exp_pos (sh x))]
  have hmono :
      ((1 - p - v) * ((Real.exp ((3 / 5) * a) + Real.exp ((3 / 5) * (18 / 125))) / 2) +
        p * Real.exp (3 * (3 / 5) * a) + v * Real.exp (5 * (3 / 5) * a)) / Real.exp (sh x) ≤
      ((1 - p - v) / 2) * Real.exp ((3 / 5) * L x - sh x) +
      ((1 - p - v) / 2) * Real.exp ((3 / 5) * (18 / 125) - sh x) +
      p * Real.exp (3 * (3 / 5) * L x - sh x) +
      v * Real.exp (5 * (3 / 5) * L x - sh x) := by
    have hrew :
        ((1 - p - v) * ((Real.exp ((3 / 5) * a) + Real.exp ((3 / 5) * (18 / 125))) / 2) +
          p * Real.exp (3 * (3 / 5) * a) + v * Real.exp (5 * (3 / 5) * a)) / Real.exp (sh x) =
        ((1 - p - v) / 2) * Real.exp ((3 / 5) * a - sh x) +
        ((1 - p - v) / 2) * Real.exp ((3 / 5) * (18 / 125) - sh x) +
        p * Real.exp (3 * (3 / 5) * a - sh x) +
        v * Real.exp (5 * (3 / 5) * a - sh x) := by
      simp only [Real.exp_sub]
      ring
    rw [hrew]
    have he1 : Real.exp ((3 / 5) * a - sh x) ≤ Real.exp ((3 / 5) * L x - sh x) :=
      Real.exp_le_exp.mpr (by dsimp [L]; linarith)
    have he3 : Real.exp (3 * (3 / 5) * a - sh x) ≤ Real.exp (3 * (3 / 5) * L x - sh x) :=
      Real.exp_le_exp.mpr (by dsimp [L]; linarith)
    have he5 : Real.exp (5 * (3 / 5) * a - sh x) ≤ Real.exp (5 * (3 / 5) * L x - sh x) :=
      Real.exp_le_exp.mpr (by dsimp [L]; linarith)
    nlinarith
  set Φ : ℝ → ℝ := fun z =>
    ((1 - p - v) / 2) * Real.exp ((3 / 5) * L z - sh z) +
    ((1 - p - v) / 2) * Real.exp ((3 / 5) * (18 / 125) - sh z) +
    p * Real.exp (3 * (3 / 5) * L z - sh z) +
    v * Real.exp (5 * (3 / 5) * L z - sh z)
  -- Check `Φ 1 ≤ 1` and `Φ 2 ≤ 1`
  have hΦ1 : Φ 1 ≤ 1 := by
    dsimp [Φ, L, sh, p, v]
    have b1 := exp_le_pow8_cubic (z := (3 / 5) * ((9033 / 10000) * 1 + 1056 / 10000) -
        (3 / 5) * (639 / 1000) * 1) (by norm_num) (by norm_num)
    have b2 := exp_neg_le_inv_pow8_quad (z := (3 / 5) * (18 / 125) -
        (3 / 5) * (639 / 1000) * 1) (by norm_num)
    have b3 := exp_le_pow8_cubic (z := 3 * (3 / 5) * ((9033 / 10000) * 1 + 1056 / 10000) -
        (3 / 5) * (639 / 1000) * 1) (by norm_num) (by norm_num)
    have b4 := exp_le_pow8_cubic (z := 5 * (3 / 5) * ((9033 / 10000) * 1 + 1056 / 10000) -
        (3 / 5) * (639 / 1000) * 1) (by norm_num) (by norm_num)
    linarith
  have hΦ2 : Φ 2 ≤ 1 := by
    dsimp [Φ, L, sh, p, v]
    have b1 := exp_le_pow8_cubic (z := (3 / 5) * ((9033 / 10000) * 2 + 1056 / 10000) -
        (3 / 5) * (639 / 1000) * 2) (by norm_num) (by norm_num)
    have b2 := exp_neg_le_inv_pow8_quad (z := (3 / 5) * (18 / 125) -
        (3 / 5) * (639 / 1000) * 2) (by norm_num)
    have b3 := exp_le_pow8_cubic (z := 3 * (3 / 5) * ((9033 / 10000) * 2 + 1056 / 10000) -
        (3 / 5) * (639 / 1000) * 2) (by norm_num) (by norm_num)
    have b4 := exp_le_pow8_cubic (z := 5 * (3 / 5) * ((9033 / 10000) * 2 + 1056 / 10000) -
        (3 / 5) * (639 / 1000) * 2) (by norm_num) (by norm_num)
    linarith
  -- Convex combination `x = (2 - x) · 1 + (x - 1) · 2`
  set s1 : ℝ := 2 - x
  set s2 : ℝ := x - 1
  have hs1 : 0 ≤ s1 := by dsimp [s1]; linarith
  have hs2 : 0 ≤ s2 := by dsimp [s2]; linarith
  have hs12 : s1 + s2 = 1 := by dsimp [s1, s2]; ring
  have haff : ∀ (m c : ℝ),
      Real.exp (m * x + c) ≤ s1 * Real.exp (m * 1 + c) + s2 * Real.exp (m * 2 + c) := by
    intro m c
    have heq : m * x + c = s1 * (m * 1 + c) + s2 * (m * 2 + c) := by dsimp [s1, s2]; ring
    rw [heq]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hs1 hs2 hs12
  have hconv : Φ x ≤ s1 * Φ 1 + s2 * Φ 2 := by
    have e1 := haff ((3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000))
      ((3 / 5) * (1056 / 10000))
    have e2 := haff (-(3 / 5) * (639 / 1000)) ((3 / 5) * (18 / 125))
    have e3 := haff (3 * (3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000))
      (3 * (3 / 5) * (1056 / 10000))
    have e4 := haff (5 * (3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000))
      (5 * (3 / 5) * (1056 / 10000))
    have hΦx : Φ x =
        ((1 - p - v) / 2) * Real.exp (((3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * x +
          (3 / 5) * (1056 / 10000)) +
        ((1 - p - v) / 2) * Real.exp ((-(3 / 5) * (639 / 1000)) * x + (3 / 5) * (18 / 125)) +
        p * Real.exp ((3 * (3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * x +
          3 * (3 / 5) * (1056 / 10000)) +
        v * Real.exp ((5 * (3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * x +
          5 * (3 / 5) * (1056 / 10000)) := by
      dsimp [Φ, L, sh]; ring_nf
    have hΦ1' : Φ 1 =
        ((1 - p - v) / 2) * Real.exp (((3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * 1 +
          (3 / 5) * (1056 / 10000)) +
        ((1 - p - v) / 2) * Real.exp ((-(3 / 5) * (639 / 1000)) * 1 + (3 / 5) * (18 / 125)) +
        p * Real.exp ((3 * (3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * 1 +
          3 * (3 / 5) * (1056 / 10000)) +
        v * Real.exp ((5 * (3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * 1 +
          5 * (3 / 5) * (1056 / 10000)) := by
      dsimp [Φ, L, sh]; ring_nf
    have hΦ2' : Φ 2 =
        ((1 - p - v) / 2) * Real.exp (((3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * 2 +
          (3 / 5) * (1056 / 10000)) +
        ((1 - p - v) / 2) * Real.exp ((-(3 / 5) * (639 / 1000)) * 2 + (3 / 5) * (18 / 125)) +
        p * Real.exp ((3 * (3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * 2 +
          3 * (3 / 5) * (1056 / 10000)) +
        v * Real.exp ((5 * (3 / 5) * (9033 / 10000) - (3 / 5) * (639 / 1000)) * 2 +
          5 * (3 / 5) * (1056 / 10000)) := by
      dsimp [Φ, L, sh]; ring_nf
    rw [hΦx, hΦ1', hΦ2']
    nlinarith
  calc ((1 - p - v) * ((Real.exp ((3 / 5) * a) + Real.exp ((3 / 5) * (18 / 125))) / 2) +
        p * Real.exp (3 * (3 / 5) * a) + v * Real.exp (5 * (3 / 5) * a)) / Real.exp (sh x)
      ≤ Φ x := hmono
    _ ≤ s1 * Φ 1 + s2 * Φ 2 := hconv
    _ ≤ s1 * 1 + s2 * 1 := by nlinarith
    _ = 1 := by linarith

/-- Global tail bound `exp(u · (S(m, B) - 256^(14/15))) ≤ (7 / 8) · (1 / 1024)` across all
`1 ≤ B ≤ m ≤ 256`. -/
lemma total_tail_exp_le {B m : ℝ} (_hB1 : 1 ≤ B) (hBm : B ≤ m) (hmr : m ≤ 256) :
    Real.exp ((3 / 5) * ((3 / 5) * (256 - m) + (13 / 10000) * (32 * (256 - m) + 4 * B) +
      (639 / 1000) * m - (256 : ℝ) ^ (14 / 15 : ℝ))) ≤
      (7 / 8 : ℝ) * (1 / 1024) := by
  have h256 : (4422 / 25 : ℝ) ≤ (256 : ℝ) ^ (14 / 15 : ℝ) := by
    have h15 : (4422 / 25 : ℝ) ^ (15 : ℕ) ≤ ((256 : ℝ) ^ (14 / 15 : ℝ)) ^ (15 : ℕ) := by
      rw [← Real.rpow_natCast ((256 : ℝ) ^ (14 / 15 : ℝ)), ← Real.rpow_mul (by norm_num)]
      rw [show (14 / 15 : ℝ) * ((15 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    by_contra hgt
    push Not at hgt
    have hlt : ((256 : ℝ) ^ (14 / 15 : ℝ)) ^ (15 : ℕ) < (4422 / 25 : ℝ) ^ (15 : ℕ) :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith
  have hexp_arg :
      (3 / 5) * ((3 / 5) * (256 - m) + (13 / 10000) * (32 * (256 - m) + 4 * B) +
        (639 / 1000) * m - (256 : ℝ) ^ (14 / 15 : ℝ)) ≤ -(7173 / 1000 : ℝ) := by
    linarith
  refine (Real.exp_le_exp.mpr hexp_arg).trans ?_
  have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he7 : (2718 / 1000 : ℝ) ^ (7 : ℕ) ≤ Real.exp 7 := by
    have hp := pow_le_pow_left₀ (by norm_num) he1 7
    rwa [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * 1 = 7 by norm_num] at hp
  have he_rem : (1173 / 1000 : ℝ) ≤ Real.exp (173 / 1000) := by
    have := Real.add_one_le_exp (173 / 1000 : ℝ); linarith
  have he_pos : (8192 / 7 : ℝ) ≤ Real.exp (7173 / 1000) := by
    calc (8192 / 7 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (7 : ℕ) * (1173 / 1000) := by norm_num
      _ ≤ Real.exp 7 * Real.exp (173 / 1000) := by gcongr
      _ = Real.exp (7 + 173 / 1000) := (Real.exp_add _ _).symm
      _ = Real.exp (7173 / 1000) := by norm_num
  rw [Real.exp_neg]
  have hexp_pos : 0 < Real.exp (7173 / 1000) := Real.exp_pos _
  rw [inv_le_comm₀ hexp_pos (by norm_num)]
  linarith

end Cert1415

end TruthMines.Results.FullBasisFormulaDegree
