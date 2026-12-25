module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TruthMines.Results.PadicQuarticArtinBounds.DyadicCubicElimination

/-!
# Improved Upper Bound `v₄(2) ≤ 2653` for Dyadic Quartic Forms

This module proves that every homogeneous quartic polynomial `F : MvPolynomial (Fin n) ℚ_[2]`
in `n > 2653` variables over the 2-adic rationals `ℚ_[2]` admits a nontrivial zero `x ≠ 0`,
establishing `v₄(2) ≤ 2653` and improving Jan H. Dumke's 2014 bound `v₄(2) ≤ 3191` by `538`
variables.

## Proof Architecture

1. **Symmetrized Quartic Shift Algebra**: constructs symmetrized degree-2 (`quarticQuadSym`) and
   degree-1 (`quarticLinSym`) shift forms, proving exact multilinear splitting formulas for
   completely orthogonal and skew-orthogonal subspaces together with triangular linear
   independence.
2. **Dyadic Valuation & Master Hensel Tools**: establishes level normalization mod 4, pairwise
   binary Hensel cross-cubic divisibility, 3-level `(0, 1, 2)` prefix cancellation mod `8 · 16^k`,
   the fourth-power master prefix-pivot theorem, and a unified 1-variable quadratic-Newton Hensel
   criterion on `ℤ_[2]`.
3. **Stage 1 (Orthogonal Base Triple)**: extracts 3 completely orthogonal vectors of dyadic
   levels `(0, 1, 2)` (up to `2^r` scaling of the form) within dimension `2653`.
4. **Stage 2A (Maximal-Level Subspace Chain)**: when no completely orthogonal vector of level `3`
   exists, descends through `S₃ ⊃ S₄ ⊃ S₅ ⊃ S₆` with `(r₃, r₂, r₁) = (3, 18, 52)`
   (`dyadicCQLBound 3 18 52 = 2653`), eliminating equal-level pairs at levels `2`, `1`, and `0`.
5. **Stage 2B (Four Complete Levels)**: when 4 completely orthogonal vectors of levels
   `(0, 1, 2, 3)` exist, constructs a minimal-level pair `(e₄, e₅)` at cost `(3, 15, 35)`
   (`dyadicCQLBound 3 15 35 = 2216 ≤ 2653`) and resolves all `10` level pairs `0 ≤ l₄ ≤ l₅ ≤ 3`.
-/

@[expose] public section

namespace TruthMines.Results.PadicQuarticArtinBounds

open Module Polynomial

section SymmetrizedQuarticShifts

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Pointwise sum of two polarized quadratic forms. -/
def PolarizedQuadForm.add (Q₁ Q₂ : PolarizedQuadForm K V) : PolarizedQuadForm K V where
  toFun x := Q₁ x + Q₂ x
  polar := Q₁.polar + Q₂.polar
  map_smul_sq a x := by
    rw [Q₁.map_smul_sq, Q₂.map_smul_sq, mul_add]
  map_add_polar x y := by
    simp only [Q₁.map_add_polar, Q₂.map_add_polar, LinearMap.add_apply]
    ring

@[simp]
lemma PolarizedQuadForm.add_apply (Q₁ Q₂ : PolarizedQuadForm K V) (x : V) :
    (Q₁.add Q₂) x = Q₁ x + Q₂ x := rfl

@[simp]
lemma PolarizedQuadForm.add_polar (Q₁ Q₂ : PolarizedQuadForm K V) (x y : V) :
    (Q₁.add Q₂).polar x y = Q₁.polar x y + Q₂.polar x y := rfl

/-- Symmetrized degree-2 shift quadratic form `v ↦ quarticQuad M x₁ x₂ v + quarticQuad M x₂ x₁ v`. -/
def quarticQuadSym (M : QuadrilinearForm K V) (x₁ x₂ : V) : PolarizedQuadForm K V :=
  (quarticQuad M x₁ x₂).add (quarticQuad M x₂ x₁)

@[simp]
lemma quarticQuadSym_apply (M : QuadrilinearForm K V) (x₁ x₂ v : V) :
    quarticQuadSym M x₁ x₂ v = quarticQuad M x₁ x₂ v + quarticQuad M x₂ x₁ v := rfl

lemma quarticQuadSym_comm (M : QuadrilinearForm K V) (x₁ x₂ v : V) :
    quarticQuadSym M x₁ x₂ v = quarticQuadSym M x₂ x₁ v := by
  rw [quarticQuadSym_apply, quarticQuadSym_apply, add_comm]

lemma quarticQuadSym_self (M : QuadrilinearForm K V) (x v : V) :
    quarticQuadSym M x x v = 2 * quarticQuad M x x v := by
  simp [quarticQuadSym_apply, two_mul]

/-- Symmetrized degree-1 shift linear functional summing `quarticLin M` over all 6 permutations of
`(x₁, x₂, x₃)`. -/
def quarticLinSym (M : QuadrilinearForm K V) (x₁ x₂ x₃ : V) : V →ₗ[K] K :=
  quarticLin M x₁ x₂ x₃ + quarticLin M x₁ x₃ x₂ + quarticLin M x₂ x₁ x₃ +
    quarticLin M x₂ x₃ x₁ + quarticLin M x₃ x₁ x₂ + quarticLin M x₃ x₂ x₁

@[simp]
lemma quarticLinSym_apply (M : QuadrilinearForm K V) (x₁ x₂ x₃ v : V) :
    quarticLinSym M x₁ x₂ x₃ v =
      quarticLin M x₁ x₂ x₃ v + quarticLin M x₁ x₃ x₂ v + quarticLin M x₂ x₁ x₃ v +
        quarticLin M x₂ x₃ x₁ v + quarticLin M x₃ x₁ x₂ v + quarticLin M x₃ x₂ x₁ v := by
  simp [quarticLinSym, add_assoc]

lemma quarticLinSym_self (M : QuadrilinearForm K V) (x v : V) :
    quarticLinSym M x x x v = 6 * quarticLin M x x x v := by
  simp only [quarticLinSym_apply]
  ring

lemma quarticLin_self_eval (M : QuadrilinearForm K V) (x : V) :
    quarticLin M x x x x = 4 * quarticEval M x := by
  simp only [quarticLin_apply, quarticEval]
  ring

lemma quarticQuadSym_polar_eq (M : QuadrilinearForm K V) (x₁ x₂ u w : V) :
    (quarticQuadSym M x₁ x₂).polar u w = quarticLinSym M x₁ x₂ u w := by
  simp only [quarticQuadSym, PolarizedQuadForm.add_polar, quarticQuad, quarticLinSym_apply,
    quarticLin_apply, LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma quarticQuadSym_eq_cubicQuad (M : QuadrilinearForm K V) (a u : V) :
    ∀ w : V, quarticQuadSym M a u w = cubicQuad (quarticCubic M a) u w := by
  intro w
  simp only [quarticQuadSym_apply, quarticQuad_apply, cubicQuad_apply, quarticCubic,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma quarticLinSym_two_eq_two_cubicLin (M : QuadrilinearForm K V) (a u w : V) :
    quarticLinSym M a u u w = 2 * cubicLin (quarticCubic M a) u u w := by
  simp only [quarticLinSym_apply, quarticLin_apply, cubicLin_apply, quarticCubic,
    LinearMap.coe_mk, AddHom.coe_mk]
  ring

lemma quarticCubic_eval_add_left (M : QuadrilinearForm K V) (x₁ x₂ v : V) :
    cubicEval (quarticCubic M (x₁ + x₂)) v =
      cubicEval (quarticCubic M x₁) v + cubicEval (quarticCubic M x₂) v := by
  simp only [quarticCubic_eval, map_add, LinearMap.add_apply]
  ring

lemma quarticCubic_eval_smul_left (M : QuadrilinearForm K V) (c : K) (x v : V) :
    cubicEval (quarticCubic M (c • x)) v = c * cubicEval (quarticCubic M x) v := by
  simp only [quarticCubic_eval, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma quarticEval_skew_pair (M : QuadrilinearForm K V) {x y : V}
    (hlin : quarticLin M x x x y = 0) (hquad : quarticQuad M x x y = 0) (a b : K) :
    quarticEval M (a • x + b • y) =
      a ^ 4 * quarticEval M x + a * b ^ 3 * cubicEval (quarticCubic M x) y +
        b ^ 4 * quarticEval M y := by
  rw [quarticEval_add, quarticEval_smul, quarticEval_smul]
  have h1 : quarticLin M (a • x) (a • x) (a • x) (b • y) = a ^ 3 * b * quarticLin M x x x y := by
    simp only [quarticLin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h2 : quarticQuad M (a • x) (a • x) (b • y) = a ^ 2 * b ^ 2 * quarticQuad M x x y := by
    simp only [quarticQuad_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h3 : cubicEval (quarticCubic M (a • x)) (b • y) =
      a * b ^ 3 * cubicEval (quarticCubic M x) y := by
    rw [quarticCubic_eval_smul_left, cubicEval_smul]
    ring
  rw [h1, h2, h3, hlin, hquad]
  ring

lemma quarticEval_orth_pair (M : QuadrilinearForm K V) {x y : V}
    (hlin : quarticLin M x x x y = 0) (hquad : quarticQuad M x x y = 0)
    (hcub : cubicEval (quarticCubic M x) y = 0) (a b : K) :
    quarticEval M (a • x + b • y) = a ^ 4 * quarticEval M x + b ^ 4 * quarticEval M y := by
  rw [quarticEval_skew_pair M hlin hquad a b, hcub]
  ring

/-- Complete pairwise and triple orthogonality predicate for a `k`-tuple `e : Fin k → V`:
all symmetrized degree-1, degree-2, and degree-3 cross shifts from earlier to later vectors
vanish. -/
structure IsCompletelyOrthogonal (M : QuadrilinearForm K V) {k : ℕ} (e : Fin k → V) : Prop where
  cub : ∀ (i j : Fin k), i.1 < j.1 → cubicEval (quarticCubic M (e i)) (e j) = 0
  quad : ∀ (i j l : Fin k), i.1 ≤ j.1 → j.1 < l.1 → quarticQuadSym M (e i) (e j) (e l) = 0
  lin : ∀ (i j l m : Fin k), i.1 ≤ j.1 → j.1 ≤ l.1 → l.1 < m.1 →
    quarticLinSym M (e i) (e j) (e l) (e m) = 0

/-- If `y` lies in the span of `e₀, …, e_{s-1}` and `v` satisfies `quarticLinSym`, `quarticQuadSym`,
and `quarticCubic` orthogonality against `(e₀, …, e_{s-1})` (assuming `2` and `6` are invertible in
`K`), then `quarticEval M (y + v) = quarticEval M y + quarticEval M v`. -/
lemma quarticEval_add_of_span_orth {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (M : QuadrilinearForm K V)
    {s : ℕ} (e : Fin s → V) (c : Fin s → K) (v : V)
    (hcub : ∀ i : Fin s, cubicEval (quarticCubic M (e i)) v = 0)
    (hquad : ∀ i j : Fin s, i.1 ≤ j.1 → quarticQuadSym M (e i) (e j) v = 0)
    (hlin : ∀ i j l : Fin s, i.1 ≤ j.1 → j.1 ≤ l.1 → quarticLinSym M (e i) (e j) (e l) v = 0) :
    quarticEval M ((∑ i : Fin s, c i • e i) + v) =
      quarticEval M (∑ i : Fin s, c i • e i) + quarticEval M v := by
  let y := ∑ i : Fin s, c i • e i
  rw [quarticEval_add M y v]
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h6 : (6 : K) ≠ 0 := by norm_num
  have hquad_sym : ∀ i j : Fin s, quarticQuadSym M (e i) (e j) v = 0 := by
    intro i j
    rcases le_total i.1 j.1 with hij | hji
    · exact hquad i j hij
    · rw [quarticQuadSym_comm]
      exact hquad j i hji
  have hlin_sym : ∀ i j l : Fin s, quarticLinSym M (e i) (e j) (e l) v = 0 := by
    intro i j l
    have hperm : ∀ a b d : Fin s,
        quarticLinSym M (e a) (e b) (e d) v = quarticLinSym M (e b) (e a) (e d) v ∧
        quarticLinSym M (e a) (e b) (e d) v = quarticLinSym M (e a) (e d) (e b) v := by
      intro a b d
      constructor <;> (simp only [quarticLinSym_apply]; ring)
    rcases le_total i.1 j.1 with hij | hji
    · rcases le_total j.1 l.1 with hjl | hlj
      · exact hlin i j l hij hjl
      · rcases le_total i.1 l.1 with hil | hli
        · rw [(hperm i j l).2]; exact hlin i l j hil hlj
        · rw [(hperm i j l).2, (hperm i l j).1]; exact hlin l i j hli hij
    · rcases le_total i.1 l.1 with hil | hli
      · rw [(hperm i j l).1]; exact hlin j i l hji hil
      · rcases le_total j.1 l.1 with hjl | hlj
        · rw [(hperm i j l).1, (hperm j i l).2]; exact hlin j l i hjl hli
        · rw [(hperm i j l).2, (hperm i l j).1, (hperm l i j).2]; exact hlin l j i hlj hji
  have hC0 : cubicEval (quarticCubic M y) v = 0 := by
    have : ∀ (S : Finset (Fin s)),
        cubicEval (quarticCubic M (∑ i ∈ S, c i • e i)) v = 0 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [quarticCubic_eval]
      | cons a S ha ih =>
        rw [Finset.sum_cons, quarticCubic_eval_add_left, quarticCubic_eval_smul_left,
          hcub a, mul_zero, zero_add, ih]
    exact this Finset.univ
  have hQ0 : quarticQuad M y y v = 0 := by
    have haddQ : ∀ a b z : V,
        quarticQuadSym M (a + b) z v = quarticQuadSym M a z v + quarticQuadSym M b z v := by
      intro a b z
      simp only [quarticQuadSym_apply, quarticQuad_apply, map_add, LinearMap.add_apply]
      ring
    have hsmulQ : ∀ (r : K) (a z : V),
        quarticQuadSym M (r • a) z v = r * quarticQuadSym M a z v := by
      intro r a z
      simp only [quarticQuadSym_apply, quarticQuad_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring
    have hy_ej : ∀ j : Fin s, quarticQuadSym M y (e j) v = 0 := by
      intro j
      have : ∀ S : Finset (Fin s), quarticQuadSym M (∑ i ∈ S, c i • e i) (e j) v = 0 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [quarticQuadSym_apply, quarticQuad_apply]
        | cons a S _ ih => rw [Finset.sum_cons, haddQ, hsmulQ, hquad_sym a j, mul_zero, zero_add, ih]
      exact this Finset.univ
    have hy_y : quarticQuadSym M y y v = 0 := by
      have : ∀ S : Finset (Fin s), quarticQuadSym M (∑ j ∈ S, c j • e j) y v = 0 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [quarticQuadSym_apply, quarticQuad_apply]
        | cons j S _ ih =>
          rw [Finset.sum_cons, haddQ, hsmulQ, quarticQuadSym_comm M (e j) y v, hy_ej j,
            mul_zero, zero_add, ih]
      exact this Finset.univ
    rw [quarticQuadSym_self] at hy_y
    exact (mul_eq_zero.mp hy_y).resolve_left h2
  have hL0 : quarticLin M y y y v = 0 := by
    have haddL : ∀ a b x₂ x₃ : V,
        quarticLinSym M (a + b) x₂ x₃ v =
          quarticLinSym M a x₂ x₃ v + quarticLinSym M b x₂ x₃ v := by
      intro a b x₂ x₃
      simp only [quarticLinSym_apply, quarticLin_apply, map_add, LinearMap.add_apply]
      ring
    have hsmulL : ∀ (r : K) (a x₂ x₃ : V),
        quarticLinSym M (r • a) x₂ x₃ v = r * quarticLinSym M a x₂ x₃ v := by
      intro r a x₂ x₃
      simp only [quarticLinSym_apply, quarticLin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hswap12 : ∀ x₁ x₂ x₃ : V,
        quarticLinSym M x₁ x₂ x₃ v = quarticLinSym M x₂ x₁ x₃ v := by
      intro x₁ x₂ x₃; simp only [quarticLinSym_apply]; ring
    have hswap13 : ∀ x₁ x₂ x₃ : V,
        quarticLinSym M x₁ x₂ x₃ v = quarticLinSym M x₃ x₂ x₁ v := by
      intro x₁ x₂ x₃; simp only [quarticLinSym_apply]; ring
    have hy1 : ∀ j l : Fin s, quarticLinSym M y (e j) (e l) v = 0 := by
      intro j l
      have : ∀ S : Finset (Fin s), quarticLinSym M (∑ i ∈ S, c i • e i) (e j) (e l) v = 0 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [quarticLinSym_apply, quarticLin_apply]
        | cons i S _ ih =>
          rw [Finset.sum_cons, haddL, hsmulL, hlin_sym i j l, mul_zero, zero_add, ih]
      exact this Finset.univ
    have hy2 : ∀ l : Fin s, quarticLinSym M y y (e l) v = 0 := by
      intro l
      have : ∀ S : Finset (Fin s), quarticLinSym M (∑ j ∈ S, c j • e j) y (e l) v = 0 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [quarticLinSym_apply, quarticLin_apply]
        | cons j S _ ih =>
          rw [Finset.sum_cons, haddL, hsmulL, hswap12 (e j) y (e l), hy1 j l,
            mul_zero, zero_add, ih]
      exact this Finset.univ
    have hy3 : quarticLinSym M y y y v = 0 := by
      have : ∀ S : Finset (Fin s), quarticLinSym M (∑ l ∈ S, c l • e l) y y v = 0 := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp [quarticLinSym_apply, quarticLin_apply]
        | cons l S _ ih =>
          rw [Finset.sum_cons, haddL, hsmulL, hswap13 (e l) y y, hy2 l, mul_zero, zero_add, ih]
      exact this Finset.univ
    rw [quarticLinSym_self] at hy3
    exact (mul_eq_zero.mp hy3).resolve_left h6
  rw [hC0, hQ0, hL0]
  ring

lemma quarticEval_completelyOrthogonal {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (M : QuadrilinearForm K V)
    {k : ℕ} {e : Fin k → V} (horth : IsCompletelyOrthogonal M e) (c : Fin k → K) :
    quarticEval M (∑ i : Fin k, c i • e i) = ∑ i : Fin k, (c i) ^ 4 * quarticEval M (e i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e_init : Fin k → V := fun i => e (Fin.castSucc i)
    let c_init : Fin k → K := fun i => c (Fin.castSucc i)
    have horth_init : IsCompletelyOrthogonal M e_init :=
      { cub := fun i j hij => horth.cub (Fin.castSucc i) (Fin.castSucc j) hij
        quad := fun i j l hij hjl =>
          horth.quad (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc l) hij hjl
        lin := fun i j l m hij hjl hlm =>
          horth.lin (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc l) (Fin.castSucc m)
            hij hjl hlm }
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hv := quarticEval_add_of_span_orth M e_init c_init (c (Fin.last k) • e (Fin.last k))
      (fun i => by
        rw [cubicEval_smul, horth.cub (Fin.castSucc i) (Fin.last k) i.2, mul_zero])
      (fun i j hij => by
        rw [(quarticQuadSym M _ _).map_smul_sq,
          horth.quad (Fin.castSucc i) (Fin.castSucc j) (Fin.last k) hij j.2, mul_zero])
      (fun i j l hij hjl => by
        rw [map_smul, smul_eq_mul,
          horth.lin (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc l) (Fin.last k) hij hjl l.2,
          mul_zero])
    rw [hv, ih horth_init c_init, quarticEval_smul]

/-- Triangular linear independence (Dumke Lemma 3 for quartics): if `F(e_i) ≠ 0` for all `i` and
`quarticLinSym M (e_i) (e_i) (e_i) (e_j) = 0` for all `i < j` over a characteristic-zero field `K`,
then `e` is `K`-linearly independent. -/
lemma linearIndependent_of_quarticLinSym_zero {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (M : QuadrilinearForm K V)
    {k : ℕ} (e : Fin k → V)
    (hnz : ∀ i : Fin k, quarticEval M (e i) ≠ 0)
    (horth : ∀ i j : Fin k, i.1 < j.1 → quarticLinSym M (e i) (e i) (e i) (e j) = 0)
    (c : Fin k → K) (hsum : ∑ i : Fin k, c i • e i = 0) :
    ∀ i : Fin k, c i = 0 := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    have hc0 : c 0 = 0 := by
      let φ := quarticLinSym M (e 0) (e 0) (e 0)
      have happ : φ (∑ i : Fin (k + 1), c i • e i) = 0 := by rw [hsum, map_zero]
      rw [map_sum, Fin.sum_univ_succ] at happ
      have htail : ∑ j : Fin k, φ (c j.succ • e j.succ) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [map_smul, smul_eq_mul, horth 0 j.succ (Nat.succ_pos j.1), mul_zero]
      rw [htail, add_zero, map_smul, smul_eq_mul] at happ
      have hφ0 : φ (e 0) ≠ 0 := by
        dsimp [φ]
        rw [quarticLinSym_self, quarticLin_self_eval]
        have h24 : (6 : K) * 4 ≠ 0 := by norm_num
        rw [← mul_assoc]
        exact mul_ne_zero h24 (hnz 0)
      exact (mul_eq_zero.mp happ).resolve_right hφ0
    have hsum_tail : ∑ j : Fin k, c j.succ • e j.succ = 0 := by
      rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hsum
      exact hsum
    have htail0 := ih (fun j => e j.succ) (fun j => hnz j.succ)
      (fun i j hij => horth i.succ j.succ (Nat.succ_lt_succ hij))
      (fun j => c j.succ) hsum_tail
    intro i
    refine Fin.cases hc0 htail0 i

end SymmetrizedQuarticShifts

section DyadicArithmeticAndMasterTools

lemma dyadic_norm_two_int : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
  simpa using (PadicInt.norm_p (p := 2))

lemma dyadic_norm_two_rat : ‖(2 : ℚ_[2])‖ = (1 / 2 : ℝ) := by
  have h : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  linarith

lemma padicInt_two_pow_dvd_iff_norm_le (m : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ m ∣ x ↔ ‖x‖ ≤ (1 / 2 : ℝ) ^ m := by
  constructor
  · rintro ⟨d, rfl⟩
    rw [norm_mul, norm_pow, dyadic_norm_two_int]
    have hd : ‖d‖ ≤ 1 := PadicInt.norm_le_one d
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    nlinarith
  · intro hle
    have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    let y : ℚ_[2] := (2 : ℚ_[2]) ^ (-(m : ℤ)) * (x : ℚ_[2])
    have hy_norm : ‖y‖ ≤ 1 := by
      dsimp [y]
      rw [norm_mul, norm_zpow, dyadic_norm_two_rat, zpow_neg, zpow_natCast, PadicInt.norm_coe]
      have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      calc ((1 / 2 : ℝ) ^ m)⁻¹ * ‖x‖
          ≤ ((1 / 2 : ℝ) ^ m)⁻¹ * (1 / 2 : ℝ) ^ m := by gcongr
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hp_pos)
    refine ⟨⟨y, hy_norm⟩, ?_⟩
    apply Subtype.ext
    change (x : ℚ_[2]) = ((2 : ℚ_[2]) ^ m) * ((2 : ℚ_[2]) ^ (-(m : ℤ)) * (x : ℚ_[2]))
    rw [← zpow_natCast (2 : ℚ_[2]) m, ← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero,
      one_mul]

lemma dyadic_int_even_or_odd (x : ℤ_[2]) :
    (∃ k : ℤ_[2], x = 2 * k) ∨ (∃ k : ℤ_[2], x = 1 + 2 * k) := by
  have hlt : x.appr 1 < 2 := by simpa using PadicInt.appr_lt x 1
  have hdvd : (2 : ℤ_[2]) ∣ (x - (x.appr 1 : ℤ_[2])) := by
    simpa using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 x)
  rcases hdvd with ⟨k, hk⟩
  have hcases : x.appr 1 = 0 ∨ x.appr 1 = 1 := by omega
  rcases hcases with h0 | h1
  · left; refine ⟨k, ?_⟩; rw [h0] at hk; linear_combination hk
  · right; refine ⟨k, ?_⟩; rw [h1] at hk; linear_combination hk

lemma dyadic_unit_iff_odd (u : ℤ_[2]) :
    ‖u‖ = 1 ↔ ∃ k : ℤ_[2], u = 1 + 2 * k := by
  constructor
  · intro hu
    rcases dyadic_int_even_or_odd u with ⟨k, rfl⟩ | hodd
    · exfalso
      have hle : ‖(2 : ℤ_[2]) * k‖ ≤ (1 / 2 : ℝ) := by
        simpa using (padicInt_two_pow_dvd_iff_norm_le 1 (2 * k)).mp ⟨k, by ring⟩
      linarith
    · exact hodd
  · rintro ⟨k, rfl⟩
    have h2k : ‖(2 : ℤ_[2]) * k‖ ≤ (1 / 2 : ℝ) := by
      simpa using (padicInt_two_pow_dvd_iff_norm_le 1 (2 * k)).mp ⟨k, by ring⟩
    have h1 : ‖(1 : ℤ_[2])‖ = 1 := norm_one
    have hlt : ‖(2 : ℤ_[2]) * k‖ < ‖(1 : ℤ_[2])‖ := by linarith
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left (le_of_lt hlt), h1]

lemma dyadic_unit_mod4_cases (u : ℤ_[2]) (hu : ‖u‖ = 1) :
    (∃ k : ℤ_[2], u = 1 + 4 * k) ∨ (∃ k : ℤ_[2], u = 3 + 4 * k) := by
  obtain ⟨d, rfl⟩ := (dyadic_unit_iff_odd u).mp hu
  rcases dyadic_int_even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; exact ⟨k, by ring⟩
  · right; exact ⟨k, by ring⟩

lemma exists_dyadic_int_eq_two_pow_mul_unit {x : ℤ_[2]} (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : ℤ_[2]), ‖u‖ = 1 ∧ x = (2 : ℤ_[2]) ^ k * u := by
  have hx_coe : (x : ℚ_[2]) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  let v : ℤ := (x : ℚ_[2]).valuation
  have hx_norm : ‖(x : ℚ_[2])‖ = (2 : ℝ) ^ (-v) :=
    Padic.norm_eq_zpow_neg_valuation hx_coe
  have hv_nonneg : 0 ≤ v := by
    by_contra hnot
    have hlt : v < 0 := not_le.mp hnot
    have h1 : (1 : ℤ) ≤ -v := by omega
    have hge : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ (-v) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
    have hle1 : ‖(x : ℚ_[2])‖ ≤ 1 := by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one x
    rw [hx_norm] at hle1
    have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (-v) := by simpa using hge
    linarith
  let k : ℕ := v.toNat
  have hk : (k : ℤ) = v := Int.toNat_of_nonneg hv_nonneg
  let uq : ℚ_[2] := (2 : ℚ_[2]) ^ (-v) * (x : ℚ_[2])
  have huq : ‖uq‖ = 1 := by
    dsimp [uq]
    rw [norm_mul, norm_zpow, dyadic_norm_two_rat, hx_norm]
    have h2inv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h2inv, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
  let u : ℤ_[2] := ⟨uq, le_of_eq huq⟩
  have hu_norm : ‖u‖ = 1 := by rw [← PadicInt.norm_coe]; exact huq
  refine ⟨k, u, hu_norm, ?_⟩
  apply Subtype.ext
  change (x : ℚ_[2]) = (2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ (-v) * (x : ℚ_[2]))
  rw [← zpow_natCast (2 : ℚ_[2]) k, hk, ← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel,
    zpow_zero, one_mul]

/-- Exact dyadic level normalization mod 4: any vector `v` with `quarticEval M v ≠ 0` rescales by a
nonzero power of `2` to `v' = (2 : ℚ_[2]) ^ (-q) • v` with `quarticEval M v' = 2 ^ l * u`,
`l < 4`, and `‖u‖ = 1`. -/
lemma quartic_level_normalize {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) {v : V} (hv : quarticEval M v ≠ 0) :
    ∃ (q : ℤ) (l : ℕ) (u : ℤ_[2]),
      l < 4 ∧ ‖u‖ = 1 ∧ (2 : ℚ_[2]) ^ (-q) ≠ 0 ∧
      quarticEval M (((2 : ℚ_[2]) ^ (-q)) • v) = ((2 : ℤ_[2]) ^ l * u : ℤ_[2]) := by
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  let val : ℤ := (quarticEval M v).valuation
  let q : ℤ := val / 4
  let r : ℤ := val % 4
  have hr0 : 0 ≤ r := Int.emod_nonneg val (by norm_num)
  have hr4 : r < 4 := Int.emod_lt_of_pos val (by norm_num)
  let l : ℕ := r.toNat
  have hl_eq : (l : ℤ) = r := Int.toNat_of_nonneg hr0
  have hl_lt : l < 4 := by omega
  let uq : ℚ_[2] := (2 : ℚ_[2]) ^ (-val) * quarticEval M v
  have huq_norm : ‖uq‖ = 1 := by
    dsimp [uq]
    have hvn : ‖quarticEval M v‖ = (2 : ℝ) ^ (-val) := by
      simpa using (Padic.norm_eq_zpow_neg_valuation (p := 2) hv)
    rw [norm_mul, norm_zpow, dyadic_norm_two_rat, hvn]
    have h2inv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h2inv, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
  let u : ℤ_[2] := ⟨uq, le_of_eq huq_norm⟩
  have hu_norm : ‖u‖ = 1 := by rw [← PadicInt.norm_coe]; exact huq_norm
  refine ⟨q, l, u, hl_lt, hu_norm, zpow_ne_zero (-q) h2_ne, ?_⟩
  rw [quarticEval_smul]
  have hfv : quarticEval M v = (2 : ℚ_[2]) ^ val * (u : ℚ_[2]) := by
    change quarticEval M v = (2 : ℚ_[2]) ^ val * ((2 : ℚ_[2]) ^ (-val) * quarticEval M v)
    rw [← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero, one_mul]
  have hsplit : (-q + (-q + (-q + -q))) + val = (l : ℤ) := by
    rw [hl_eq]; dsimp [q, r]; omega
  have hpow4 : ((2 : ℚ_[2]) ^ (-q)) ^ 4 =
      (2 : ℚ_[2]) ^ (-q) * ((2 : ℚ_[2]) ^ (-q) * ((2 : ℚ_[2]) ^ (-q) * (2 : ℚ_[2]) ^ (-q))) := by
    ring
  rw [hfv, hpow4, ← mul_assoc, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne,
    ← zpow_add₀ h2_ne, hsplit, zpow_natCast]
  push_cast
  rfl

/-- Unified 1-variable quartic Hensel root criterion on `ℤ_[2]`:
for `P(X) = c₄ X⁴ + c₃ X³ + c₂ X² + c₁ X + c₀`, if at `a : ℤ_[2]` either classical Hensel holds
(`‖P(a)‖ < ‖P'(a)‖²`) or Dumke's quadratic boundary holds (`‖P(a)‖ ≤ ‖P'(a)‖²`,
`0 < ‖P'(a)‖ < 1`, and `2 ∣ (6 c₄ a² + 3 c₃ a + c₂)`), then `P` has an exact root `z : ℤ_[2]`. -/
lemma exists_quartic_poly_root_of_hensel (c₄ c₃ c₂ c₁ c₀ a : ℤ_[2])
    (h :
      let val := c₄ * a ^ 4 + c₃ * a ^ 3 + c₂ * a ^ 2 + c₁ * a + c₀
      let der := 4 * c₄ * a ^ 3 + 3 * c₃ * a ^ 2 + 2 * c₂ * a + c₁
      ‖val‖ < ‖der‖ ^ 2 ∨
      (‖val‖ ≤ ‖der‖ ^ 2 ∧ 0 < ‖der‖ ∧ ‖der‖ < 1 ∧
        (2 : ℤ_[2]) ∣ (6 * c₄ * a ^ 2 + 3 * c₃ * a + c₂))) :
    ∃ z : ℤ_[2], c₄ * z ^ 4 + c₃ * z ^ 3 + c₂ * z ^ 2 + c₁ * z + c₀ = 0 := by
  let P : Polynomial ℤ_[2] :=
    C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
  have heval : ∀ x : ℤ_[2], P.eval x = c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ := by
    intro x; simp [P]
  have hderiv : P.derivative.eval a = 4 * c₄ * a ^ 3 + 3 * c₃ * a ^ 2 + 2 * c₂ * a + c₁ := by
    simp [P]; ring
  have hcoeff2 : (P.comp (X + C a)).coeff 2 = 6 * c₄ * a ^ 2 + 3 * c₃ * a + c₂ := by
    let G := P.comp (X + C a)
    have hdd : G.divX.divX.eval 0 = G.coeff 2 := by
      have hG := poly_taylor3_decomp G
      have h1 : G.divX = C (G.coeff 1) + C (G.coeff 2) * X + X ^ 2 * G.divX.divX.divX := by
        have hmul : X * G.divX + C (G.coeff 0) =
            X * (C (G.coeff 1) + C (G.coeff 2) * X + X ^ 2 * G.divX.divX.divX) + C (G.coeff 0) := by
          calc X * G.divX + C (G.coeff 0) = G := X_mul_divX_add G
            _ = C (G.coeff 0) + C (G.coeff 1) * X + C (G.coeff 2) * X ^ 2 +
                X ^ 3 * G.divX.divX.divX := hG
            _ = X * (C (G.coeff 1) + C (G.coeff 2) * X + X ^ 2 * G.divX.divX.divX) +
                C (G.coeff 0) := by ring
        have hmul' : X * G.divX =
            X * (C (G.coeff 1) + C (G.coeff 2) * X + X ^ 2 * G.divX.divX.divX) :=
          add_right_cancel hmul
        exact mul_left_cancel₀ X_ne_zero hmul'
      have h2 : G.divX.divX = C (G.coeff 2) + X * G.divX.divX.divX := by
        have h10 : G.divX.coeff 0 = G.coeff 1 := coeff_divX
        have hmul : X * G.divX.divX + C (G.coeff 1) =
            X * (C (G.coeff 2) + X * G.divX.divX.divX) + C (G.coeff 1) := by
          calc X * G.divX.divX + C (G.coeff 1)
              = X * G.divX.divX + C (G.divX.coeff 0) := by rw [h10]
            _ = G.divX := X_mul_divX_add G.divX
            _ = C (G.coeff 1) + C (G.coeff 2) * X + X ^ 2 * G.divX.divX.divX := h1
            _ = X * (C (G.coeff 2) + X * G.divX.divX.divX) + C (G.coeff 1) := by ring
        exact mul_left_cancel₀ X_ne_zero (add_right_cancel hmul)
      have hev := congr_arg (Polynomial.eval 0) h2
      simpa using hev
    rw [← hdd]
    have hG_eq : G =
        C (c₄ * a ^ 4 + c₃ * a ^ 3 + c₂ * a ^ 2 + c₁ * a + c₀) +
          X * (C (4 * c₄ * a ^ 3 + 3 * c₃ * a ^ 2 + 2 * c₂ * a + c₁) +
            X * (C (6 * c₄ * a ^ 2 + 3 * c₃ * a + c₂) +
              X * (C (4 * c₄ * a + c₃) + X * C c₄))) := by
      dsimp [G, P]
      simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, map_add, map_mul, map_pow]
      have h2c : C (2 : ℤ_[2]) = 2 := map_ofNat C 2
      have h3c : C (3 : ℤ_[2]) = 3 := map_ofNat C 3
      have h4c : C (4 : ℤ_[2]) = 4 := map_ofNat C 4
      have h6c : C (6 : ℤ_[2]) = 6 := map_ofNat C 6
      rw [h2c, h3c, h4c, h6c]
      ring
    have hdiv1 : G.divX =
        C (4 * c₄ * a ^ 3 + 3 * c₃ * a ^ 2 + 2 * c₂ * a + c₁) +
          X * (C (6 * c₄ * a ^ 2 + 3 * c₃ * a + c₂) +
            X * (C (4 * c₄ * a + c₃) + X * C c₄)) := by
      have hc0 := comp_X_add_C_coeff_zero P a
      rw [heval a] at hc0
      have hmul : X * G.divX + C (G.coeff 0) =
          X * (C (4 * c₄ * a ^ 3 + 3 * c₃ * a ^ 2 + 2 * c₂ * a + c₁) +
            X * (C (6 * c₄ * a ^ 2 + 3 * c₃ * a + c₂) +
              X * (C (4 * c₄ * a + c₃) + X * C c₄))) + C (G.coeff 0) := by
        rw [X_mul_divX_add G, hc0]
        linear_combination hG_eq
      exact mul_left_cancel₀ X_ne_zero (add_right_cancel hmul)
    have hdiv2 : G.divX.divX =
        C (6 * c₄ * a ^ 2 + 3 * c₃ * a + c₂) +
          X * (C (4 * c₄ * a + c₃) + X * C c₄) := by
      have hc1 : G.divX.coeff 0 = 4 * c₄ * a ^ 3 + 3 * c₃ * a ^ 2 + 2 * c₂ * a + c₁ := by
        rw [coeff_divX, comp_X_add_C_coeff_one P a, hderiv]
      have hmul : X * G.divX.divX + C (G.divX.coeff 0) =
          X * (C (6 * c₄ * a ^ 2 + 3 * c₃ * a + c₂) +
            X * (C (4 * c₄ * a + c₃) + X * C c₄)) + C (G.divX.coeff 0) := by
        rw [X_mul_divX_add G.divX, hc1]
        linear_combination hdiv1
      exact mul_left_cancel₀ X_ne_zero (add_right_cancel hmul)
    rw [hdiv2]
    simp
  dsimp only at h
  rw [← heval a, ← hderiv] at h
  have hcond : ‖P.eval a‖ < ‖P.derivative.eval a‖ ^ 2 ∨
      (‖P.eval a‖ = ‖P.derivative.eval a‖ ^ 2 ∧
        0 < ‖P.derivative.eval a‖ ∧
        ‖P.derivative.eval a‖ < 1 ∧
        ‖(P.comp (X + C a)).coeff 2‖ < 1) := by
    rcases h with hlt | ⟨hle, hpos, hlt1, hdvd2⟩
    · exact Or.inl hlt
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, hpos, hlt1, ?_⟩
        rw [hcoeff2]
        have hle_half : ‖6 * c₄ * a ^ 2 + 3 * c₃ * a + c₂‖ ≤ (1 / 2 : ℝ) := by
          simpa using (padicInt_two_pow_dvd_iff_norm_le 1 _).mp hdvd2
        linarith
  obtain ⟨z, hz, _⟩ := dumke_hensel_lemma P a hcond
  exact ⟨z, by rwa [← heval z]⟩

/-- **Pairwise Binary Hensel Cross-Cubic Valuation Bound**:
if `x` (normalized at level `l₁ < 4`) and `y` (normalized at level `l₂ < 4`) satisfy
`quarticLin M x x x y = 0` and `quarticQuad M x x y = 0` under `hNoZero`, then
`c = cubicEval (quarticCubic M x) y` belongs to `ℤ_[2]` and is divisible by
`2 ^ ((l₁ + 3 * l₂ + 1) / 4)`. -/
lemma pairwise_cubic_val_dvd {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (hNoZero : ∀ v : V, v ≠ 0 → quarticEval M v ≠ 0)
    {x y : V} {l₁ l₂ : ℕ} {u₁ u₂ : ℤ_[2]}
    (_hl₁ : l₁ < 4) (_hl₂ : l₂ < 4) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hx : quarticEval M x = ((2 : ℤ_[2]) ^ l₁ * u₁ : ℤ_[2]))
    (hy : quarticEval M y = ((2 : ℤ_[2]) ^ l₂ * u₂ : ℤ_[2]))
    (hlin : quarticLin M x x x y = 0) (hquad : quarticQuad M x x y = 0) :
    ∃ cz : ℤ_[2], cubicEval (quarticCubic M x) y = (cz : ℚ_[2]) ∧
      (2 : ℤ_[2]) ^ ((l₁ + 3 * l₂ + 1) / 4) ∣ cz := by
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, quarticEval_zero] at hy
    have hnorm : ‖((2 : ℤ_[2]) ^ l₂ * u₂ : ℤ_[2])‖ = (1 / 2 : ℝ) ^ l₂ := by
      rw [norm_mul, norm_pow, dyadic_norm_two_int, hu₂, mul_one]
    have h0' : ((2 : ℤ_[2]) ^ l₂ * u₂ : ℤ_[2]) = 0 := Subtype.ext hy.symm
    rw [h0', norm_zero] at hnorm
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ l₂ := by positivity
    linarith
  let c : ℚ_[2] := cubicEval (quarticCubic M x) y
  by_cases hc0 : c = 0
  · exact ⟨0, by simp [c, hc0], dvd_zero _⟩
  · have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    let v : ℤ := c.valuation
    have hv_bound : ¬ (4 * v + 3 ≤ (l₁ : ℤ) + 3 * (l₂ : ℤ)) := by
      intro hle
      let uc_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-v) * c
      have huc_norm : ‖uc_q‖ = 1 := by
        dsimp [uc_q]
        have hcn : ‖c‖ = (2 : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hc0
        rw [norm_mul, norm_zpow, dyadic_norm_two_rat, hcn]
        have h2inv : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
        rw [h2inv, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
      let uc : ℤ_[2] := ⟨uc_q, le_of_eq huc_norm⟩
      have huc : ‖uc‖ = 1 := by rw [← PadicInt.norm_coe]; exact huc_norm
      have hc_eq : c = (2 : ℚ_[2]) ^ v * (uc : ℚ_[2]) := by
        change c = (2 : ℚ_[2]) ^ v * ((2 : ℚ_[2]) ^ (-v) * c)
        rw [← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero, one_mul]
      let m_int : ℤ := (l₁ : ℤ) + 3 * (l₂ : ℤ) - 4 * v - 3
      have hm_nonneg : 0 ≤ m_int := by omega
      let m : ℕ := m_int.toNat
      have hm_eq : (m : ℤ) = m_int := Int.toNat_of_nonneg hm_nonneg
      obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel
        ((2 : ℤ_[2]) ^ m * u₁) 0 0 uc (2 * u₂) 0 (by
          left
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
            zero_add, huc, one_pow]
          rw [norm_mul, dyadic_norm_two_int, hu₂]
          norm_num)
      let s : ℤ := v - (l₂ : ℤ) + 1
      let a_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-s) * (z : ℚ_[2])
      let w : V := a_q • x + (1 : ℚ_[2]) • y
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hx_ne : quarticEval M x ≠ 0 := by
          rw [hx]
          intro h0
          have h0' : ((2 : ℤ_[2]) ^ l₁ * u₁ : ℤ_[2]) = 0 := Subtype.ext h0
          have hnorm : ‖((2 : ℤ_[2]) ^ l₁ * u₁ : ℤ_[2])‖ = (1 / 2 : ℝ) ^ l₁ := by
            rw [norm_mul, norm_pow, dyadic_norm_two_int, hu₁, mul_one]
          rw [h0', norm_zero] at hnorm
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ l₁ := by positivity
          linarith
        let e2 : Fin 2 → V := ![x, y]
        have hli := linearIndependent_of_quarticLinSym_zero M e2
          (fun i => by
            fin_cases i
            · exact hx_ne
            · exact hNoZero y hy_ne)
          (fun i j hij => by
            fin_cases i <;> fin_cases j
            · exact absurd hij (by decide)
            · change quarticLinSym M x x x y = 0
              rw [quarticLinSym_self, hlin, mul_zero]
            · exact absurd hij (by decide)
            · exact absurd hij (by decide))
          ![a_q, 1]
          (by simpa [Fin.sum_univ_two, e2, w] using hw0)
        exact one_ne_zero (hli 1)
      have hev : quarticEval M w = 0 := by
        dsimp [w]
        rw [quarticEval_skew_pair M hlin hquad a_q 1, hx, hy]
        change a_q ^ 4 * (((2 : ℤ_[2]) ^ l₁ * u₁ : ℤ_[2]) : ℚ_[2]) + a_q * 1 ^ 3 * c +
          1 ^ 4 * (((2 : ℤ_[2]) ^ l₂ * u₂ : ℤ_[2]) : ℚ_[2]) = 0
        rw [hc_eq]
        have hz_coe :
            ((2 : ℚ_[2]) ^ m * (u₁ : ℚ_[2])) * (z : ℚ_[2]) ^ 4 +
              (uc : ℚ_[2]) * (z : ℚ_[2]) + 2 * (u₂ : ℚ_[2]) = 0 := by
          have hz0 : (((((2 : ℤ_[2]) ^ m * u₁) * z ^ 4 + uc * z + 2 * u₂ : ℤ_[2]) : ℚ_[2])) = 0 := by
            have hzz : ((2 : ℤ_[2]) ^ m * u₁) * z ^ 4 + uc * z + 2 * u₂ = 0 := by
              linear_combination hz
            rw [hzz, PadicInt.coe_zero]
          have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
          push_cast at hz0
          rw [h2coe] at hz0
          linear_combination hz0
        have hl₁_coe : (((2 : ℤ_[2]) ^ l₁ * u₁ : ℤ_[2]) : ℚ_[2]) =
            (2 : ℚ_[2]) ^ l₁ * (u₁ : ℚ_[2]) := by norm_cast
        have hl₂_coe : (((2 : ℤ_[2]) ^ l₂ * u₂ : ℤ_[2]) : ℚ_[2]) =
            (2 : ℚ_[2]) ^ l₂ * (u₂ : ℚ_[2]) := by norm_cast
        rw [hl₁_coe, hl₂_coe]
        have hexp1 : ((2 : ℚ_[2]) ^ (-s)) ^ 4 * (2 : ℚ_[2]) ^ l₁ =
            (2 : ℚ_[2]) ^ ((l₂ : ℤ) - 1) * (2 : ℚ_[2]) ^ m := by
          have hp4 : ((2 : ℚ_[2]) ^ (-s)) ^ 4 =
              (2 : ℚ_[2]) ^ (-s) * ((2 : ℚ_[2]) ^ (-s) *
                ((2 : ℚ_[2]) ^ (-s) * (2 : ℚ_[2]) ^ (-s))) := by ring
          rw [hp4, ← zpow_natCast (2 : ℚ_[2]) l₁, ← zpow_natCast (2 : ℚ_[2]) m,
            ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne,
            ← zpow_add₀ h2_ne]
          congr 1
          omega
        have hexp2 : (2 : ℚ_[2]) ^ (-s) * (2 : ℚ_[2]) ^ v = (2 : ℚ_[2]) ^ ((l₂ : ℤ) - 1) := by
          rw [← zpow_add₀ h2_ne]; congr 1; dsimp [s]; omega
        have hexp3 : (2 : ℚ_[2]) ^ l₂ = (2 : ℚ_[2]) ^ ((l₂ : ℤ) - 1) * 2 := by
          have h1 : (2 : ℚ_[2]) ^ ((l₂ : ℤ) - 1) * (2 : ℚ_[2]) ^ (1 : ℤ) =
              (2 : ℚ_[2]) ^ (l₂ : ℤ) := by
            rw [← zpow_add₀ h2_ne]; congr 1; omega
          rw [← zpow_natCast (2 : ℚ_[2]) l₂, ← h1, zpow_one]
        dsimp [a_q]
        calc ((2 : ℚ_[2]) ^ (-s) * (z : ℚ_[2])) ^ 4 * ((2 : ℚ_[2]) ^ l₁ * (u₁ : ℚ_[2])) +
              ((2 : ℚ_[2]) ^ (-s) * (z : ℚ_[2])) * 1 ^ 3 * ((2 : ℚ_[2]) ^ v * (uc : ℚ_[2])) +
              1 ^ 4 * ((2 : ℚ_[2]) ^ l₂ * (u₂ : ℚ_[2]))
            = (((2 : ℚ_[2]) ^ (-s)) ^ 4 * (2 : ℚ_[2]) ^ l₁) * ((u₁ : ℚ_[2]) * (z : ℚ_[2]) ^ 4) +
              ((2 : ℚ_[2]) ^ (-s) * (2 : ℚ_[2]) ^ v) * ((uc : ℚ_[2]) * (z : ℚ_[2])) +
              (2 : ℚ_[2]) ^ l₂ * (u₂ : ℚ_[2]) := by ring
          _ = (2 : ℚ_[2]) ^ ((l₂ : ℤ) - 1) *
              (((2 : ℚ_[2]) ^ m * (u₁ : ℚ_[2])) * (z : ℚ_[2]) ^ 4 +
                (uc : ℚ_[2]) * (z : ℚ_[2]) + 2 * (u₂ : ℚ_[2])) := by
              rw [hexp1, hexp2, hexp3]; ring
          _ = 0 := by rw [hz_coe, mul_zero]
      exact hNoZero w hw_ne hev
    have hv_gt : (l₁ : ℤ) + 3 * (l₂ : ℤ) < 4 * v + 3 := not_le.mp hv_bound
    let k : ℕ := (l₁ + 3 * l₂ + 1) / 4
    have hv_ge_k : (k : ℤ) ≤ v := by dsimp [k]; omega
    have hcn : ‖c‖ = (2 : ℝ) ^ (-v) := Padic.norm_eq_zpow_neg_valuation hc0
    have hnorm_le : ‖c‖ ≤ (1 / 2 : ℝ) ^ k := by
      rw [hcn]
      have h2inv : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [one_div, inv_pow, zpow_neg, zpow_natCast]
      rw [h2inv]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hc_le1 : ‖c‖ ≤ 1 := by
      have hk1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    let cz : ℤ_[2] := ⟨c, hc_le1⟩
    refine ⟨cz, rfl, ?_⟩
    rw [padicInt_two_pow_dvd_iff_norm_le]
    rw [← PadicInt.norm_coe]
    exact hnorm_le

/-- **Universal 3-Level Prefix Cancellation**:
given odd units `u₀, u₁, u₂ : ℤ_[2]`, scale `k : ℕ`, and `S : ℤ_[2]` with `16^k ∣ S`, there exist
`a₀, a₁, a₂ : ℤ_[2]` such that `8 · 16^k ∣ (u₀ a₀⁴ + 2 u₁ a₁⁴ + 4 u₂ a₂⁴ + S)`. -/
lemma exists_prefix_cancel {u₀ u₁ u₂ : ℤ_[2]} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (k : ℕ) {S : ℤ_[2]} (hS : (16 : ℤ_[2]) ^ k ∣ S) :
    ∃ a₀ a₁ a₂ : ℤ_[2],
      (8 : ℤ_[2]) * (16 : ℤ_[2]) ^ k ∣
        (u₀ * a₀ ^ 4 + 2 * u₁ * a₁ ^ 4 + 4 * u₂ * a₂ ^ 4 + S) := by
  rcases hS with ⟨s₀, rfl⟩
  obtain ⟨k₀, rfl⟩ := (dyadic_unit_iff_odd u₀).mp hu₀
  obtain ⟨k₁, rfl⟩ := (dyadic_unit_iff_odd u₁).mp hu₁
  obtain ⟨k₂, rfl⟩ := (dyadic_unit_iff_odd u₂).mp hu₂
  obtain ⟨b₀, s₁, hs₁⟩ : ∃ b₀ s₁ : ℤ_[2], (1 + 2 * k₀) * b₀ ^ 4 + s₀ = 2 * s₁ := by
    rcases dyadic_int_even_or_odd s₀ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨0, m, by ring⟩
    · exact ⟨1, k₀ + m + 1, by ring⟩
  obtain ⟨b₁, s₂, hs₂⟩ : ∃ b₁ s₂ : ℤ_[2], (1 + 2 * k₁) * b₁ ^ 4 + s₁ = 2 * s₂ := by
    rcases dyadic_int_even_or_odd s₁ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨0, m, by ring⟩
    · exact ⟨1, k₁ + m + 1, by ring⟩
  obtain ⟨b₂, s₃, hs₃⟩ : ∃ b₂ s₃ : ℤ_[2], (1 + 2 * k₂) * b₂ ^ 4 + s₂ = 2 * s₃ := by
    rcases dyadic_int_even_or_odd s₂ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨0, m, by ring⟩
    · exact ⟨1, k₂ + m + 1, by ring⟩
  refine ⟨(2 : ℤ_[2]) ^ k * b₀, (2 : ℤ_[2]) ^ k * b₁, (2 : ℤ_[2]) ^ k * b₂, s₃, ?_⟩
  have h16 : ((2 : ℤ_[2]) ^ k) ^ 4 = (16 : ℤ_[2]) ^ k := by
    rw [← pow_mul, mul_comm k 4, pow_mul]; norm_num
  have hcomb : (1 + 2 * k₀) * b₀ ^ 4 + 2 * ((1 + 2 * k₁) * b₁ ^ 4) +
      4 * ((1 + 2 * k₂) * b₂ ^ 4) + s₀ = 8 * s₃ := by
    linear_combination hs₁ + 2 * hs₂ + 4 * hs₃
  calc (1 + 2 * k₀) * ((2 : ℤ_[2]) ^ k * b₀) ^ 4 +
        2 * (1 + 2 * k₁) * ((2 : ℤ_[2]) ^ k * b₁) ^ 4 +
        4 * (1 + 2 * k₂) * ((2 : ℤ_[2]) ^ k * b₂) ^ 4 + (16 : ℤ_[2]) ^ k * s₀
      = (16 : ℤ_[2]) ^ k * ((1 + 2 * k₀) * b₀ ^ 4 + 2 * ((1 + 2 * k₁) * b₁ ^ 4) +
          4 * ((1 + 2 * k₂) * b₂ ^ 4) + s₀) := by
        rw [mul_pow, mul_pow, mul_pow, h16]; ring
    _ = (8 : ℤ_[2]) * (16 : ℤ_[2]) ^ k * s₃ := by rw [hcomb]; ring

/-- **Master Fourth-Power Prefix-Pivot Lemma**:
given normalized base vectors `(e₀, e₁, e₂)` of levels `(0, 1, 2)` and two vectors `w₀, w₁`
satisfying the additive splitting formula `F(∑ c_i e_i + w) = ∑ c_i⁴ F(e_i) + F(w)` and nonvanishing
`∑ c_i e_i + w ≠ 0` (`r ∈ {0, 1}`), if `F(w₀) = 2^{4k + l} u_q` (`l ∈ {0, 1, 2}`, `‖u_q‖ = 1`) and
`F(w₁) - F(w₀) = 2^{4k + 3} u_d` (`‖u_d‖ = 1`), then `F` has a nontrivial zero! -/
lemma master_prefix_pivot_zero {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V)
    {e : Fin 3 → V} {u₀ u₁ u₂ : ℤ_[2]}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (he₀ : quarticEval M (e 0) = (u₀ : ℚ_[2]))
    (he₁ : quarticEval M (e 1) = ((2 * u₁ : ℤ_[2]) : ℚ_[2]))
    (he₂ : quarticEval M (e 2) = ((4 * u₂ : ℤ_[2]) : ℚ_[2]))
    {w₀ w₁ : V}
    (hsplit₀ : ∀ c : Fin 3 → ℚ_[2],
      quarticEval M ((∑ i : Fin 3, c i • e i) + w₀) =
        (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (e i)) + quarticEval M w₀)
    (hsplit₁ : ∀ c : Fin 3 → ℚ_[2],
      quarticEval M ((∑ i : Fin 3, c i • e i) + w₁) =
        (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (e i)) + quarticEval M w₁)
    (hnz₀ : ∀ c : Fin 3 → ℚ_[2], (∑ i : Fin 3, c i • e i) + w₀ ≠ 0)
    (hnz₁ : ∀ c : Fin 3 → ℚ_[2], (∑ i : Fin 3, c i • e i) + w₁ ≠ 0)
    (k l : ℕ) (hl : l < 3) {q₀ q₁ u_q u_d : ℤ_[2]}
    (hu_q : ‖u_q‖ = 1) (hu_d : ‖u_d‖ = 1)
    (hq₀ : quarticEval M w₀ = (q₀ : ℚ_[2]))
    (hq₁ : quarticEval M w₁ = (q₁ : ℚ_[2]))
    (hq₀_val : q₀ = (2 : ℤ_[2]) ^ (4 * k + l) * u_q)
    (hdiff_val : q₁ - q₀ = (2 : ℤ_[2]) ^ (4 * k + 3) * u_d) :
    ∃ x : V, x ≠ 0 ∧ quarticEval M x = 0 := by
  have h16k_eq : (2 : ℤ_[2]) ^ (4 * k) = (16 : ℤ_[2]) ^ k := by
    rw [pow_mul]; norm_num
  have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  obtain ⟨k_q, hk_q⟩ := (dyadic_unit_iff_odd u_q).mp hu_q
  obtain ⟨k_d, hk_d⟩ := (dyadic_unit_iff_odd u_d).mp hu_d
  obtain ⟨k₀, hk₀⟩ := (dyadic_unit_iff_odd u₀).mp hu₀
  obtain ⟨k₁, hk₁⟩ := (dyadic_unit_iff_odd u₁).mp hu₁
  obtain ⟨k₂, hk₂⟩ := (dyadic_unit_iff_odd u₂).mp hu₂
  obtain ⟨idx, u_piv, hu_piv, hidx_val, c_rest, hc_idx, hc_lt, m, hm_eq, hidx_pow⟩ :
      ∃ (idx : Fin 3) (u_piv : ℤ_[2]), ‖u_piv‖ = 1 ∧ idx.1 = l ∧
        ∃ (c_rest : Fin 3 → ℤ_[2]), c_rest idx = 0 ∧ (∀ j : Fin 3, j.1 < l → c_rest j = 0) ∧
        ∃ (m : ℤ_[2]),
          (2 : ℤ_[2]) ^ (4 * k + l) * u_piv +
            (u₀ * (c_rest 0) ^ 4 + 2 * u₁ * (c_rest 1) ^ 4 + 4 * u₂ * (c_rest 2) ^ 4) + q₀ =
            (2 : ℤ_[2]) ^ (4 * k + 3) * m ∧
          quarticEval M (e idx) = (((2 : ℤ_[2]) ^ l * u_piv : ℤ_[2]) : ℚ_[2]) := by
    rcases hl_cases with rfl | rfl | rfl
    · have hstep0 : u₀ + u_q = 2 * (k₀ + k_q + 1) := by rw [hk₀, hk_q]; ring
      obtain ⟨b₁, m₁, hm₁⟩ : ∃ b₁ m₁ : ℤ_[2], u₁ * b₁ ^ 4 + (k₀ + k_q + 1) = 2 * m₁ := by
        rcases dyadic_int_even_or_odd (k₀ + k_q + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨0, r, by rw [hr]; ring⟩
        · exact ⟨1, k₁ + r + 1, by rw [hr, hk₁]; ring⟩
      obtain ⟨b₂, m₂, hm₂⟩ : ∃ b₂ m₂ : ℤ_[2], u₂ * b₂ ^ 4 + m₁ = 2 * m₂ := by
        rcases dyadic_int_even_or_odd m₁ with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨0, r, by rw [hr]; ring⟩
        · exact ⟨1, k₂ + r + 1, by rw [hr, hk₂]; ring⟩
      refine ⟨0, u₀, hu₀, rfl, ![0, (2 : ℤ_[2]) ^ k * b₁, (2 : ℤ_[2]) ^ k * b₂], rfl,
        fun j hj => by omega, m₂, ?_, ?_⟩
      · change (2 : ℤ_[2]) ^ (4 * k + 0) * u₀ +
            (u₀ * 0 ^ 4 + 2 * u₁ * ((2 : ℤ_[2]) ^ k * b₁) ^ 4 +
              4 * u₂ * ((2 : ℤ_[2]) ^ k * b₂) ^ 4) + q₀ =
            (2 : ℤ_[2]) ^ (4 * k + 3) * m₂
        have hp4 : ∀ b : ℤ_[2], ((2 : ℤ_[2]) ^ k * b) ^ 4 = (2 : ℤ_[2]) ^ (4 * k) * b ^ 4 := by
          intro b; rw [mul_pow, ← pow_mul, mul_comm k 4]
        rw [hq₀_val, hp4 b₁, hp4 b₂, pow_add]
        have hlin_comb : u₀ + u_q + 2 * (u₁ * b₁ ^ 4) + 4 * (u₂ * b₂ ^ 4) = 8 * m₂ := by
          linear_combination hstep0 + 2 * hm₁ + 4 * hm₂
        calc (2 : ℤ_[2]) ^ (4 * k) * (2 : ℤ_[2]) ^ 0 * u₀ +
              (u₀ * 0 ^ 4 + 2 * u₁ * ((2 : ℤ_[2]) ^ (4 * k) * b₁ ^ 4) +
                4 * u₂ * ((2 : ℤ_[2]) ^ (4 * k) * b₂ ^ 4)) +
              (2 : ℤ_[2]) ^ (4 * k) * (2 : ℤ_[2]) ^ 0 * u_q
            = (2 : ℤ_[2]) ^ (4 * k) *
                (u₀ + u_q + 2 * (u₁ * b₁ ^ 4) + 4 * (u₂ * b₂ ^ 4)) := by ring
          _ = (2 : ℤ_[2]) ^ (4 * k + 3) * m₂ := by rw [hlin_comb, pow_add]; ring
      · simpa using he₀
    · have hstep1 : u₁ + u_q = 2 * (k₁ + k_q + 1) := by rw [hk₁, hk_q]; ring
      obtain ⟨b₂, m₂, hm₂⟩ : ∃ b₂ m₂ : ℤ_[2], u₂ * b₂ ^ 4 + (k₁ + k_q + 1) = 2 * m₂ := by
        rcases dyadic_int_even_or_odd (k₁ + k_q + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨0, r, by rw [hr]; ring⟩
        · exact ⟨1, k₂ + r + 1, by rw [hr, hk₂]; ring⟩
      refine ⟨1, u₁, hu₁, rfl, ![0, 0, (2 : ℤ_[2]) ^ k * b₂], rfl,
        fun j hj => by fin_cases j <;> simp at hj ⊢, m₂, ?_, ?_⟩
      · change (2 : ℤ_[2]) ^ (4 * k + 1) * u₁ +
            (u₀ * 0 ^ 4 + 2 * u₁ * 0 ^ 4 + 4 * u₂ * ((2 : ℤ_[2]) ^ k * b₂) ^ 4) + q₀ =
            (2 : ℤ_[2]) ^ (4 * k + 3) * m₂
        have hp4 : ((2 : ℤ_[2]) ^ k * b₂) ^ 4 = (2 : ℤ_[2]) ^ (4 * k) * b₂ ^ 4 := by
          rw [mul_pow, ← pow_mul, mul_comm k 4]
        rw [hq₀_val, hp4, pow_add]
        have hlin_comb : 2 * (u₁ + u_q) + 4 * (u₂ * b₂ ^ 4) = 8 * m₂ := by
          linear_combination 2 * hstep1 + 4 * hm₂
        calc (2 : ℤ_[2]) ^ (4 * k) * (2 : ℤ_[2]) ^ 1 * u₁ +
              (u₀ * 0 ^ 4 + 2 * u₁ * 0 ^ 4 +
                4 * u₂ * ((2 : ℤ_[2]) ^ (4 * k) * b₂ ^ 4)) +
              (2 : ℤ_[2]) ^ (4 * k) * (2 : ℤ_[2]) ^ 1 * u_q
            = (2 : ℤ_[2]) ^ (4 * k) * (2 * (u₁ + u_q) + 4 * (u₂ * b₂ ^ 4)) := by ring
          _ = (2 : ℤ_[2]) ^ (4 * k + 3) * m₂ := by rw [hlin_comb, pow_add]; ring
      · simpa using he₁
    · have hstep2 : u₂ + u_q = 2 * (k₂ + k_q + 1) := by rw [hk₂, hk_q]; ring
      refine ⟨2, u₂, hu₂, rfl, ![0, 0, 0], rfl,
        fun j hj => by fin_cases j <;> simp at hj ⊢, k₂ + k_q + 1, ?_, ?_⟩
      · change (2 : ℤ_[2]) ^ (4 * k + 2) * u₂ +
            (u₀ * 0 ^ 4 + 2 * u₁ * 0 ^ 4 + 4 * u₂ * 0 ^ 4) + q₀ =
            (2 : ℤ_[2]) ^ (4 * k + 3) * (k₂ + k_q + 1)
        rw [hq₀_val, pow_add]
        calc (2 : ℤ_[2]) ^ (4 * k) * (2 : ℤ_[2]) ^ 2 * u₂ +
              (u₀ * 0 ^ 4 + 2 * u₁ * 0 ^ 4 + 4 * u₂ * 0 ^ 4) +
              (2 : ℤ_[2]) ^ (4 * k) * (2 : ℤ_[2]) ^ 2 * u_q
            = (2 : ℤ_[2]) ^ (4 * k) * (4 * (u₂ + u_q)) := by ring
          _ = (2 : ℤ_[2]) ^ (4 * k + 3) * (k₂ + k_q + 1) := by rw [hstep2, pow_add]; ring
      · have h4 : ((2 : ℤ_[2]) ^ 2 * u₂ : ℤ_[2]) = 4 * u₂ := by ring
        rw [h4]; exact he₂
  -- Now choose between `w₀` (if `m` is even, i.e. `2 ∣ m`) and `w₁` (if `m` is odd, since `m + u_d` is even)!
  obtain ⟨w_sel, q_sel, hq_sel, hsplit_sel, hnz_sel, r_even, hr_eq⟩ :
      ∃ (w_sel : V) (q_sel : ℤ_[2]),
        quarticEval M w_sel = (q_sel : ℚ_[2]) ∧
        (∀ c : Fin 3 → ℚ_[2],
          quarticEval M ((∑ i : Fin 3, c i • e i) + w_sel) =
            (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (e i)) + quarticEval M w_sel) ∧
        (∀ c : Fin 3 → ℚ_[2], (∑ i : Fin 3, c i • e i) + w_sel ≠ 0) ∧
        ∃ r_even : ℤ_[2],
          (2 : ℤ_[2]) ^ (4 * k + l) * u_piv +
            (u₀ * (c_rest 0) ^ 4 + 2 * u₁ * (c_rest 1) ^ 4 + 4 * u₂ * (c_rest 2) ^ 4) + q_sel =
            (2 : ℤ_[2]) ^ (4 * k + 4) * r_even := by
    rcases dyadic_int_even_or_odd m with ⟨r_even, hmev⟩ | ⟨r_odd, hmodd⟩
    · refine ⟨w₀, q₀, hq₀, hsplit₀, hnz₀, r_even, ?_⟩
      rw [hm_eq, hmev, pow_succ]; ring
    · refine ⟨w₁, q₁, hq₁, hsplit₁, hnz₁, r_odd + k_d + 1, ?_⟩
      have hq₁_eq : q₁ = q₀ + (2 : ℤ_[2]) ^ (4 * k + 3) * u_d := by
        linear_combination hdiff_val
      have hm_ud : m + u_d = 2 * (r_odd + k_d + 1) := by rw [hmodd, hk_d]; ring
      calc (2 : ℤ_[2]) ^ (4 * k + l) * u_piv +
            (u₀ * (c_rest 0) ^ 4 + 2 * u₁ * (c_rest 1) ^ 4 + 4 * u₂ * (c_rest 2) ^ 4) + q₁
          = ((2 : ℤ_[2]) ^ (4 * k + l) * u_piv +
              (u₀ * (c_rest 0) ^ 4 + 2 * u₁ * (c_rest 1) ^ 4 + 4 * u₂ * (c_rest 2) ^ 4) + q₀) +
            (2 : ℤ_[2]) ^ (4 * k + 3) * u_d := by rw [hq₁_eq]; ring
        _ = (2 : ℤ_[2]) ^ (4 * k + 3) * (m + u_d) := by rw [hm_eq]; ring
        _ = (2 : ℤ_[2]) ^ (4 * k + 4) * (r_odd + k_d + 1) := by rw [hm_ud, pow_succ]; ring
  -- Second-stage prefix lift on the unused lower levels `< l` at scale `2^(k + 1)` so that the
  -- total sum is divisible by `2^(4 * k + l + 4) = 16 * 2^(4 * k + l)`!
  have hp4_succ : ∀ b : ℤ_[2],
      ((2 : ℤ_[2]) ^ (k + 1) * b) ^ 4 = (2 : ℤ_[2]) ^ (4 * k + 4) * b ^ 4 := by
    intro b
    rw [mul_pow, ← pow_mul]
    have hexp : (k + 1) * 4 = 4 * k + 4 := by omega
    rw [hexp]
  obtain ⟨c_full, hc_full_idx, r_final, hr_final⟩ :
      ∃ (c_full : Fin 3 → ℤ_[2]), c_full idx = 0 ∧
        ∃ r_final : ℤ_[2],
          (2 : ℤ_[2]) ^ (4 * k + l) * u_piv +
            (u₀ * (c_full 0) ^ 4 + 2 * u₁ * (c_full 1) ^ 4 + 4 * u₂ * (c_full 2) ^ 4) + q_sel =
            (2 : ℤ_[2]) ^ (4 * k + l + 4) * r_final := by
    rcases hl_cases with rfl | rfl | rfl
    · refine ⟨c_rest, hc_idx, r_even, ?_⟩
      simpa using hr_eq
    · have hc0 : c_rest 0 = 0 := hc_lt 0 (by decide)
      have hidx1 : idx = 1 := Fin.ext hidx_val
      obtain ⟨b₀', r₁, hr₁⟩ : ∃ b₀' : ℤ_[2], ∃ r₁ : ℤ_[2],
          u₀ * b₀' ^ 4 + r_even = 2 * r₁ := by
        rcases dyadic_int_even_or_odd r_even with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact ⟨0, s, by rw [hs]; ring⟩
        · exact ⟨1, k₀ + s + 1, by rw [hs, hk₀]; ring⟩
      refine ⟨![((2 : ℤ_[2]) ^ (k + 1) * b₀'), 0, c_rest 2], by rw [hidx1]; rfl, r₁, ?_⟩
      change (2 : ℤ_[2]) ^ (4 * k + 1) * u_piv +
          (u₀ * ((2 : ℤ_[2]) ^ (k + 1) * b₀') ^ 4 + 2 * u₁ * 0 ^ 4 + 4 * u₂ * (c_rest 2) ^ 4) +
          q_sel = (2 : ℤ_[2]) ^ (4 * k + 1 + 4) * r₁
      have hc1 : c_rest 1 = 0 := by rw [← hidx1]; exact hc_idx
      rw [hc0, hc1] at hr_eq
      rw [hp4_succ b₀']
      have hexp : 4 * k + 1 + 4 = (4 * k + 4) + 1 := by omega
      rw [hexp, pow_add, pow_one]
      linear_combination hr_eq + (2 : ℤ_[2]) ^ (4 * k + 4) * hr₁
    · have hc0 : c_rest 0 = 0 := hc_lt 0 (by decide)
      have hc1 : c_rest 1 = 0 := hc_lt 1 (by decide)
      have hidx2 : idx = 2 := Fin.ext hidx_val
      have hc2 : c_rest 2 = 0 := by rw [← hidx2]; exact hc_idx
      obtain ⟨b₀', r₁, hr₁⟩ : ∃ b₀' : ℤ_[2], ∃ r₁ : ℤ_[2],
          u₀ * b₀' ^ 4 + r_even = 2 * r₁ := by
        rcases dyadic_int_even_or_odd r_even with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact ⟨0, s, by rw [hs]; ring⟩
        · exact ⟨1, k₀ + s + 1, by rw [hs, hk₀]; ring⟩
      obtain ⟨b₁', r₂, hr₂⟩ : ∃ b₁' : ℤ_[2], ∃ r₂ : ℤ_[2],
          u₁ * b₁' ^ 4 + r₁ = 2 * r₂ := by
        rcases dyadic_int_even_or_odd r₁ with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact ⟨0, s, by rw [hs]; ring⟩
        · exact ⟨1, k₁ + s + 1, by rw [hs, hk₁]; ring⟩
      refine ⟨![((2 : ℤ_[2]) ^ (k + 1) * b₀'), ((2 : ℤ_[2]) ^ (k + 1) * b₁'), 0],
        by rw [hidx2]; rfl, r₂, ?_⟩
      change (2 : ℤ_[2]) ^ (4 * k + 2) * u_piv +
          (u₀ * ((2 : ℤ_[2]) ^ (k + 1) * b₀') ^ 4 +
            2 * u₁ * ((2 : ℤ_[2]) ^ (k + 1) * b₁') ^ 4 + 4 * u₂ * 0 ^ 4) +
          q_sel = (2 : ℤ_[2]) ^ (4 * k + 2 + 4) * r₂
      rw [hc0, hc1, hc2] at hr_eq
      rw [hp4_succ b₀', hp4_succ b₁']
      have hexp : 4 * k + 2 + 4 = (4 * k + 4) + 2 := by omega
      rw [hexp, pow_add]
      have hpow2 : (2 : ℤ_[2]) ^ 2 = 4 := by ring
      rw [hpow2]
      linear_combination hr_eq + (2 : ℤ_[2]) ^ (4 * k + 4) * (hr₁ + 2 * hr₂)
  -- Solve `z ^ 4 = 1 - 16 * r_final * u_piv⁻¹` via `exists_pow_four_eq_of_norm_sub_one_le`!
  have hu_piv_coe_ne : (u_piv : ℚ_[2]) ≠ 0 := by
    intro h0
    have : u_piv = 0 := Subtype.ext h0
    rw [this, norm_zero] at hu_piv
    norm_num at hu_piv
  let inv_q : ℚ_[2] := (u_piv : ℚ_[2])⁻¹
  have hinv_norm : ‖inv_q‖ = 1 := by
    dsimp [inv_q]; rw [norm_inv, PadicInt.norm_coe, hu_piv, inv_one]
  let u_inv : ℤ_[2] := ⟨inv_q, le_of_eq hinv_norm⟩
  have hu_mul_inv : u_piv * u_inv = 1 := by
    apply Subtype.ext
    change (u_piv : ℚ_[2]) * (u_piv : ℚ_[2])⁻¹ = 1
    exact mul_inv_cancel₀ hu_piv_coe_ne
  let target : ℤ_[2] := 1 - 16 * r_final * u_inv
  have htarget_norm : ‖target - 1‖ ≤ (1 / 16 : ℝ) := by
    have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (target - 1) := ⟨-(r_final * u_inv), by dsimp [target]; ring⟩
    have hpow4 : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
    rw [← hpow4]
    exact (padicInt_two_pow_dvd_iff_norm_le 4 (target - 1)).mp hdvd
  obtain ⟨z, hz⟩ := exists_pow_four_eq_of_norm_sub_one_le target htarget_norm
  let c_vec : Fin 3 → ℤ_[2] := Function.update c_full idx ((2 : ℤ_[2]) ^ k * z)
  let c_rat : Fin 3 → ℚ_[2] := fun i => (c_vec i : ℚ_[2])
  refine ⟨(∑ i : Fin 3, c_rat i • e i) + w_sel, hnz_sel c_rat, ?_⟩
  rw [hsplit_sel c_rat, hq_sel]
  have hz_eq : (2 : ℤ_[2]) ^ (4 * k + l) * u_piv * z ^ 4 +
      (u₀ * (c_full 0) ^ 4 + 2 * u₁ * (c_full 1) ^ 4 + 4 * u₂ * (c_full 2) ^ 4) + q_sel = 0 := by
    have hmul : u_piv * z ^ 4 = u_piv - 16 * r_final := by
      calc u_piv * z ^ 4 = u_piv * (1 - 16 * r_final * u_inv) := by rw [hz]
        _ = u_piv - 16 * r_final * (u_piv * u_inv) := by ring
        _ = u_piv - 16 * r_final := by rw [hu_mul_inv]; ring
    have hpow16 : (2 : ℤ_[2]) ^ (4 * k + l + 4) = (2 : ℤ_[2]) ^ (4 * k + l) * 16 := by
      rw [pow_add]; ring
    calc (2 : ℤ_[2]) ^ (4 * k + l) * u_piv * z ^ 4 +
          (u₀ * (c_full 0) ^ 4 + 2 * u₁ * (c_full 1) ^ 4 + 4 * u₂ * (c_full 2) ^ 4) + q_sel
        = (2 : ℤ_[2]) ^ (4 * k + l) * (u_piv * z ^ 4) +
          (u₀ * (c_full 0) ^ 4 + 2 * u₁ * (c_full 1) ^ 4 + 4 * u₂ * (c_full 2) ^ 4) + q_sel := by
          ring
      _ = ((2 : ℤ_[2]) ^ (4 * k + l) * u_piv +
          (u₀ * (c_full 0) ^ 4 + 2 * u₁ * (c_full 1) ^ 4 + 4 * u₂ * (c_full 2) ^ 4) + q_sel) -
          (2 : ℤ_[2]) ^ (4 * k + l + 4) * r_final := by
          rw [hmul, hpow16]; ring
      _ = 0 := by rw [hr_final, sub_self]
  have hsum_z :
      (c_vec 0) ^ 4 * u₀ + (c_vec 1) ^ 4 * (2 * u₁) + (c_vec 2) ^ 4 * (4 * u₂) =
      (2 : ℤ_[2]) ^ (4 * k + l) * u_piv * z ^ 4 +
        (u₀ * (c_full 0) ^ 4 + 2 * u₁ * (c_full 1) ^ 4 + 4 * u₂ * (c_full 2) ^ 4) := by
    have hpz : ((2 : ℤ_[2]) ^ k * z) ^ 4 = (2 : ℤ_[2]) ^ (4 * k) * z ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm k 4]
    rcases hl_cases with rfl | rfl | rfl
    · have hidx0 : idx = 0 := Fin.ext hidx_val
      subst hidx0
      have hu0_eq : u_piv = u₀ := by
        have h : (u₀ : ℚ_[2]) = (((2 : ℤ_[2]) ^ 0 * u_piv : ℤ_[2]) : ℚ_[2]) :=
          he₀.symm.trans hidx_pow
        exact Subtype.ext (by simpa using h.symm)
      subst hu0_eq
      have hv0 : c_vec 0 = (2 : ℤ_[2]) ^ k * z := Function.update_self ..
      have hv1 : c_vec 1 = c_full 1 := Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) ..
      have hv2 : c_vec 2 = c_full 2 := Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0) ..
      rw [hv0, hv1, hv2, hc_full_idx, hpz]
      ring
    · have hidx1 : idx = 1 := Fin.ext hidx_val
      subst hidx1
      have hu1_eq : u_piv = u₁ := by
        have h : ((2 * u₁ : ℤ_[2]) : ℚ_[2]) = (((2 : ℤ_[2]) ^ 1 * u_piv : ℤ_[2]) : ℚ_[2]) :=
          he₁.symm.trans hidx_pow
        have h1 : (((2 * u₁ : ℤ_[2]) : ℚ_[2])) = (2 : ℚ_[2]) * (u₁ : ℚ_[2]) := by norm_cast
        have h2 : ((((2 : ℤ_[2]) ^ 1 * u_piv : ℤ_[2]) : ℚ_[2])) = (2 : ℚ_[2]) * (u_piv : ℚ_[2]) := by
          have hp1 : (2 : ℤ_[2]) ^ 1 * u_piv = 2 * u_piv := by ring
          rw [hp1]; norm_cast
        rw [h1, h2] at h
        exact Subtype.ext (mul_left_cancel₀ (by norm_num : (2 : ℚ_[2]) ≠ 0) h.symm)
      subst hu1_eq
      have hv0 : c_vec 0 = c_full 0 := Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1) ..
      have hv1 : c_vec 1 = (2 : ℤ_[2]) ^ k * z := Function.update_self ..
      have hv2 : c_vec 2 = c_full 2 := Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1) ..
      rw [hv0, hv1, hv2, hc_full_idx, hpz, pow_succ]
      ring
    · have hidx2 : idx = 2 := Fin.ext hidx_val
      subst hidx2
      have hu2_eq : u_piv = u₂ := by
        have h : ((4 * u₂ : ℤ_[2]) : ℚ_[2]) = (((2 : ℤ_[2]) ^ 2 * u_piv : ℤ_[2]) : ℚ_[2]) :=
          he₂.symm.trans hidx_pow
        have h1 : (((4 * u₂ : ℤ_[2]) : ℚ_[2])) = (4 : ℚ_[2]) * (u₂ : ℚ_[2]) := by norm_cast
        have h2 : ((((2 : ℤ_[2]) ^ 2 * u_piv : ℤ_[2]) : ℚ_[2])) = (4 : ℚ_[2]) * (u_piv : ℚ_[2]) := by
          have hp2 : (2 : ℤ_[2]) ^ 2 * u_piv = 4 * u_piv := by ring
          rw [hp2]; norm_cast
        rw [h1, h2] at h
        exact Subtype.ext (mul_left_cancel₀ (by norm_num : (4 : ℚ_[2]) ≠ 0) h.symm)
      subst hu2_eq
      have hv0 : c_vec 0 = c_full 0 := Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2) ..
      have hv1 : c_vec 1 = c_full 1 := Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2) ..
      have hv2 : c_vec 2 = (2 : ℤ_[2]) ^ k * z := Function.update_self ..
      have h4k2 : (2 : ℤ_[2]) ^ (4 * k + 2) = (2 : ℤ_[2]) ^ (4 * k) * 4 := by
        rw [pow_add]; ring
      rw [hv0, hv1, hv2, hc_full_idx, hpz, h4k2]
      ring
  have hsum_int :
      (∑ i : Fin 3, (c_rat i) ^ 4 * quarticEval M (e i)) + (q_sel : ℚ_[2]) = 0 := by
    rw [Fin.sum_univ_three, he₀, he₁, he₂]
    have htot_z :
        (((c_vec 0) ^ 4 * u₀ + (c_vec 1) ^ 4 * (2 * u₁) + (c_vec 2) ^ 4 * (4 * u₂) +
          q_sel : ℤ_[2]) : ℚ_[2]) = 0 := by
      rw [hsum_z, hz_eq, PadicInt.coe_zero]
    push_cast at htot_z
    simpa [c_rat] using htot_z
  exact hsum_int

end DyadicArithmeticAndMasterTools

section Stage1BaseTriple

section SymmetryCharacterization

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

lemma quarticLinSym_swap12 (M : QuadrilinearForm K V) (x₁ x₂ x₃ x₄ : V) :
    quarticLinSym M x₁ x₂ x₃ x₄ = quarticLinSym M x₂ x₁ x₃ x₄ := by
  simp only [quarticLinSym_apply]; ring

lemma quarticLinSym_swap23 (M : QuadrilinearForm K V) (x₁ x₂ x₃ x₄ : V) :
    quarticLinSym M x₁ x₂ x₃ x₄ = quarticLinSym M x₁ x₃ x₂ x₄ := by
  simp only [quarticLinSym_apply]; ring

lemma quarticLinSym_swap34 (M : QuadrilinearForm K V) (x₁ x₂ x₃ x₄ : V) :
    quarticLinSym M x₁ x₂ x₃ x₄ = quarticLinSym M x₁ x₂ x₄ x₃ := by
  simp only [quarticLinSym_apply, quarticLin_apply]; ring

lemma quarticLinSym_eq_two_quarticQuadSym (M : QuadrilinearForm K V) (a b c : V) :
    quarticLinSym M a b c c = 2 * quarticQuadSym M a b c := by
  simp only [quarticLinSym_apply, quarticLin_apply, quarticQuadSym_apply, quarticQuad_apply]
  ring

lemma quarticLinSym_eq_six_cubicEval (M : QuadrilinearForm K V) (a b : V) :
    quarticLinSym M a b b b = 6 * cubicEval (quarticCubic M a) b := by
  simp only [quarticLinSym_apply, quarticLin_apply, quarticCubic_eval]
  ring

lemma quarticLinSym_add1 (M : QuadrilinearForm K V) (a b x₂ x₃ x₄ : V) :
    quarticLinSym M (a + b) x₂ x₃ x₄ =
      quarticLinSym M a x₂ x₃ x₄ + quarticLinSym M b x₂ x₃ x₄ := by
  simp only [quarticLinSym_apply, quarticLin_apply, map_add, LinearMap.add_apply]
  ring

lemma quarticLinSym_smul1 (M : QuadrilinearForm K V) (r : K) (a x₂ x₃ x₄ : V) :
    quarticLinSym M (r • a) x₂ x₃ x₄ = r * quarticLinSym M a x₂ x₃ x₄ := by
  simp only [quarticLinSym_apply, quarticLin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Over a characteristic-zero field, `IsCompletelyOrthogonal M e` is equivalent to the symmetric
vanishing of `quarticLinSym M (e i) (e j) (e l) (e m)` whenever `(i, j, l, m)` are not all equal. -/
lemma isCompletelyOrthogonal_iff_quarticLinSym {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (M : QuadrilinearForm K V) {k : ℕ} (e : Fin k → V) :
    IsCompletelyOrthogonal M e ↔
      ∀ i j l m : Fin k, ¬ (i = j ∧ j = l ∧ l = m) →
        quarticLinSym M (e i) (e j) (e l) (e m) = 0 := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h6 : (6 : K) ≠ 0 := by norm_num
  constructor
  · intro horth
    have hsorted : ∀ i j l m : Fin k,
        i.1 ≤ j.1 → j.1 ≤ l.1 → l.1 ≤ m.1 → i.1 < m.1 →
        quarticLinSym M (e i) (e j) (e l) (e m) = 0 := by
      intro i j l m hij hjl hlm him
      rcases lt_or_eq_of_le hlm with hlt_lm | heq_lm
      · exact horth.lin i j l m hij hjl hlt_lm
      · have hlm' : l = m := Fin.ext heq_lm
        subst hlm'
        rcases lt_or_eq_of_le hjl with hlt_jl | heq_jl
        · rw [quarticLinSym_eq_two_quarticQuadSym, horth.quad i j l hij hlt_jl, mul_zero]
        · have hjl' : j = l := Fin.ext heq_jl
          subst hjl'
          rw [quarticLinSym_eq_six_cubicEval, horth.cub i j him, mul_zero]
    have hs12 : ∀ a b c d : Fin k,
        ∃ a' b' : Fin k, a'.1 ≤ b'.1 ∧ ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) ∧
          quarticLinSym M (e a) (e b) (e c) (e d) = quarticLinSym M (e a') (e b') (e c) (e d) := by
      intro a b c d
      rcases le_total a.1 b.1 with h | h
      · exact ⟨a, b, h, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨b, a, h, Or.inr ⟨rfl, rfl⟩, quarticLinSym_swap12 M (e a) (e b) (e c) (e d)⟩
    have hs23 : ∀ a b c d : Fin k,
        ∃ b' c' : Fin k, b'.1 ≤ c'.1 ∧ ((b' = b ∧ c' = c) ∨ (b' = c ∧ c' = b)) ∧
          quarticLinSym M (e a) (e b) (e c) (e d) = quarticLinSym M (e a) (e b') (e c') (e d) := by
      intro a b c d
      rcases le_total b.1 c.1 with h | h
      · exact ⟨b, c, h, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨c, b, h, Or.inr ⟨rfl, rfl⟩, quarticLinSym_swap23 M (e a) (e b) (e c) (e d)⟩
    have hs34 : ∀ a b c d : Fin k,
        ∃ c' d' : Fin k, c'.1 ≤ d'.1 ∧ ((c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c)) ∧
          quarticLinSym M (e a) (e b) (e c) (e d) = quarticLinSym M (e a) (e b) (e c') (e d') := by
      intro a b c d
      rcases le_total c.1 d.1 with h | h
      · exact ⟨c, d, h, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨d, c, h, Or.inr ⟨rfl, rfl⟩, quarticLinSym_swap34 M (e a) (e b) (e c) (e d)⟩
    intro i j l m hnot
    obtain ⟨a₁, b₁, hab₁, hp₁, heq₁⟩ := hs12 i j l m
    obtain ⟨c₁, d₁, hcd₁, hp₂, heq₂⟩ := hs34 a₁ b₁ l m
    obtain ⟨b₂, c₂, hbc₂, hp₃, heq₃⟩ := hs23 a₁ b₁ c₁ d₁
    obtain ⟨a₃, b₃, hab₃, hp₄, heq₄⟩ := hs12 a₁ b₂ c₂ d₁
    obtain ⟨c₄, d₄, hcd₄, hp₅, heq₅⟩ := hs34 a₃ b₃ c₂ d₁
    obtain ⟨b₅, c₅, hbc₅, hp₆, heq₆⟩ := hs23 a₃ b₃ c₄ d₄
    have hord : a₃.1 ≤ b₅.1 ∧ b₅.1 ≤ c₅.1 ∧ c₅.1 ≤ d₄.1 := by
      have ha3 : a₃.1 ≤ b₃.1 ∧ (a₃.1 = a₁.1 ∧ b₃.1 = b₂.1 ∨ a₃.1 = b₂.1 ∧ b₃.1 = a₁.1) := by
        rcases hp₄ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hab₃, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨hab₃, Or.inr ⟨rfl, rfl⟩⟩]
      have hb2 : b₂.1 ≤ c₂.1 ∧ (b₂.1 = b₁.1 ∧ c₂.1 = c₁.1 ∨ b₂.1 = c₁.1 ∧ c₂.1 = b₁.1) := by
        rcases hp₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hbc₂, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨hbc₂, Or.inr ⟨rfl, rfl⟩⟩]
      have hc4 : c₄.1 ≤ d₄.1 ∧ (c₄.1 = c₂.1 ∧ d₄.1 = d₁.1 ∨ c₄.1 = d₁.1 ∧ d₄.1 = c₂.1) := by
        rcases hp₅ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hcd₄, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨hcd₄, Or.inr ⟨rfl, rfl⟩⟩]
      have hb5 : b₅.1 ≤ c₅.1 ∧ (b₅.1 = b₃.1 ∧ c₅.1 = c₄.1 ∨ b₅.1 = c₄.1 ∧ c₅.1 = b₃.1) := by
        rcases hp₆ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ⟨hbc₅, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨hbc₅, Or.inr ⟨rfl, rfl⟩⟩]
      omega
    have hlt_end : a₃.1 < d₄.1 := by
      rcases lt_or_eq_of_le (hord.1.trans (hord.2.1.trans hord.2.2)) with hlt | heq
      · exact hlt
      · exfalso; apply hnot
        have he1 : a₃ = b₅ := Fin.ext (by omega)
        have he2 : b₅ = c₅ := Fin.ext (by omega)
        have he3 : c₅ = d₄ := Fin.ext (by omega)
        have hs6 : a₃ = b₃ ∧ b₃ = c₄ ∧ c₄ = d₄ := by
          rcases hp₆ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he1, he2, he3⟩
          · exact ⟨he1.trans he2, he2.symm, he1.symm.trans (he1.trans (he2.trans he3))⟩
        have hs5 : a₃ = b₃ ∧ b₃ = c₂ ∧ c₂ = d₁ := by
          rcases hp₅ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs6
          · exact ⟨hs6.1, hs6.2.1.trans hs6.2.2, hs6.2.2.symm⟩
        have hs4 : a₁ = b₂ ∧ b₂ = c₂ ∧ c₂ = d₁ := by
          rcases hp₄ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs5
          · exact ⟨hs5.1.symm, hs5.1.trans hs5.2.1, hs5.2.2⟩
        have hs3 : a₁ = b₁ ∧ b₁ = c₁ ∧ c₁ = d₁ := by
          rcases hp₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs4
          · exact ⟨hs4.1.trans hs4.2.1, hs4.2.1.symm, hs4.2.1.trans hs4.2.2⟩
        have hs2 : a₁ = b₁ ∧ b₁ = l ∧ l = m := by
          rcases hp₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hs3
          · exact ⟨hs3.1, hs3.2.1.trans hs3.2.2, hs3.2.2.symm⟩
        rcases hp₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hs2
        · exact ⟨hs2.1.symm, hs2.1.trans hs2.2.1, hs2.2.2⟩
    rw [heq₁, heq₂, heq₃, heq₄, heq₅, heq₆]
    exact hsorted a₃ b₅ c₅ d₄ hord.1 hord.2.1 hord.2.2 hlt_end
  · intro hsym
    refine
      { cub := fun i j hij => by
          have h := hsym i j j j (by rintro ⟨rfl, _, _⟩; omega)
          rw [quarticLinSym_eq_six_cubicEval] at h
          exact (mul_eq_zero.mp h).resolve_left h6
        quad := fun i j l hij hjl => by
          have h := hsym i j l l (by rintro ⟨rfl, rfl, _⟩; omega)
          rw [quarticLinSym_eq_two_quarticQuadSym] at h
          exact (mul_eq_zero.mp h).resolve_left h2
        lin := fun i j l m hij hjl hlm =>
          hsym i j l m (by rintro ⟨rfl, rfl, rfl⟩; omega) }

lemma IsCompletelyOrthogonal.reindex {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {M : QuadrilinearForm K V} {k k' : ℕ} {e : Fin k → V}
    (horth : IsCompletelyOrthogonal M e) {f : Fin k' → Fin k} (hf : Function.Injective f) :
    IsCompletelyOrthogonal M (e ∘ f) := by
  rw [isCompletelyOrthogonal_iff_quarticLinSym] at horth ⊢
  intro i j l m hnot
  exact horth (f i) (f j) (f l) (f m) fun ⟨h1, h2, h3⟩ => hnot ⟨hf h1, hf h2, hf h3⟩

lemma IsCompletelyOrthogonal.smul_each {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {M : QuadrilinearForm K V} {k : ℕ} {e : Fin k → V}
    (horth : IsCompletelyOrthogonal M e) (c : Fin k → K) :
    IsCompletelyOrthogonal M (fun i => c i • e i) := by
  rw [isCompletelyOrthogonal_iff_quarticLinSym] at horth ⊢
  intro i j l m hnot
  rw [quarticLinSym_smul1, quarticLinSym_swap12, quarticLinSym_smul1,
    quarticLinSym_swap23, quarticLinSym_swap12, quarticLinSym_smul1,
    quarticLinSym_swap34, quarticLinSym_swap23, quarticLinSym_swap12, quarticLinSym_smul1]
  have h0 : quarticLinSym M (e m) (e l) (e j) (e i) = 0 :=
    horth m l j i (by rintro ⟨rfl, rfl, rfl⟩; exact hnot ⟨rfl, rfl, rfl⟩)
  rw [h0]
  ring

lemma IsCompletelyOrthogonal.smul_form {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {M : QuadrilinearForm K V} {k : ℕ} {e : Fin k → V}
    (horth : IsCompletelyOrthogonal M e) (r : K) :
    IsCompletelyOrthogonal (r • M) e := by
  refine
    { cub := fun i j hij => by
        have h : cubicEval (quarticCubic (r • M) (e i)) (e j) =
            r * cubicEval (quarticCubic M (e i)) (e j) := by
          simp only [quarticCubic_eval, LinearMap.smul_apply, smul_eq_mul]; ring
        rw [h, horth.cub i j hij, mul_zero]
      quad := fun i j l hij hjl => by
        have h : quarticQuadSym (r • M) (e i) (e j) (e l) =
            r * quarticQuadSym M (e i) (e j) (e l) := by
          simp only [quarticQuadSym_apply, quarticQuad_apply, LinearMap.smul_apply, smul_eq_mul]
          ring
        rw [h, horth.quad i j l hij hjl, mul_zero]
      lin := fun i j l m hij hjl hlm => by
        have h : quarticLinSym (r • M) (e i) (e j) (e l) (e m) =
            r * quarticLinSym M (e i) (e j) (e l) (e m) := by
          simp only [quarticLinSym_apply, quarticLin_apply, LinearMap.smul_apply, smul_eq_mul]
          ring
        rw [h, horth.lin i j l m hij hjl hlm, mul_zero] }

/-- Contracting `(e 0) + ε • (e 1)` inside a completely orthogonal `(k + 2)`-tuple produces a
completely orthogonal `(k + 1)`-tuple `Fin.cons (e 0 + ε • e 1) (fun t => e t.succ.succ)`. -/
lemma IsCompletelyOrthogonal.contract01 {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {M : QuadrilinearForm K V} {k : ℕ} {e : Fin (k + 2) → V}
    (horth : IsCompletelyOrthogonal M e) (ε : K) :
    IsCompletelyOrthogonal M (Fin.cons (e 0 + ε • e 1) (fun t : Fin k => e t.succ.succ)) := by
  rw [isCompletelyOrthogonal_iff_quarticLinSym] at horth ⊢
  let e' : Fin (k + 1) → V := Fin.cons (e 0 + ε • e 1) (fun t : Fin k => e t.succ.succ)
  -- Each vector `e' a` is a linear combination of elements of `e` supported on `S a ⊆ Fin (k + 2)`
  -- where `S 0 = {0, 1}` and `S (t + 1) = {t + 2}` are pairwise disjoint!
  have hexp : ∀ a : Fin (k + 1),
      (a = 0 ∧ e' a = e 0 + ε • e 1) ∨
      (∃ t : Fin k, a = t.succ ∧ e' a = e t.succ.succ) := by
    intro a
    refine Fin.cases ?_ ?_ a
    · exact Or.inl ⟨rfl, rfl⟩
    · intro t; exact Or.inr ⟨t, rfl, rfl⟩
  have hvan1 : ∀ (a : Fin (k + 1)) (x₂ x₃ x₄ : Fin (k + 2)),
      (∀ idx : Fin (k + 2),
        ((a = 0 ∧ (idx = 0 ∨ idx = 1)) ∨ (∃ t : Fin k, a = t.succ ∧ idx = t.succ.succ)) →
        quarticLinSym M (e idx) (e x₂) (e x₃) (e x₄) = 0) →
      quarticLinSym M (e' a) (e x₂) (e x₃) (e x₄) = 0 := by
    intro a x₂ x₃ x₄ hsupp
    rcases hexp a with ⟨ha0, hval⟩ | ⟨t, hat, hval⟩
    · rw [hval, quarticLinSym_add1, quarticLinSym_smul1,
        hsupp 0 (Or.inl ⟨ha0, Or.inl rfl⟩), hsupp 1 (Or.inl ⟨ha0, Or.inr rfl⟩)]
      ring
    · rw [hval]
      exact hsupp t.succ.succ (Or.inr ⟨t, hat, rfl⟩)
  have hdisj : ∀ {a b : Fin (k + 1)} {ia ib : Fin (k + 2)},
      ((a = 0 ∧ (ia = 0 ∨ ia = 1)) ∨ (∃ t : Fin k, a = t.succ ∧ ia = t.succ.succ)) →
      ((b = 0 ∧ (ib = 0 ∨ ib = 1)) ∨ (∃ t : Fin k, b = t.succ ∧ ib = t.succ.succ)) →
      ia = ib → a = b := by
    intro a b ia ib ha hb heq
    rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨ta, rfl, rfl⟩ <;>
      rcases hb with ⟨rfl, rfl | rfl⟩ | ⟨tb, rfl, rfl⟩
    · rfl
    · rfl
    · exfalso; have := congr_arg Fin.val heq; simp at this
    · rfl
    · rfl
    · exfalso; have := congr_arg Fin.val heq; simp only [Fin.val_succ, Fin.val_one] at this; omega
    · exfalso; have := congr_arg Fin.val heq; simp at this
    · exfalso; have := congr_arg Fin.val heq; simp only [Fin.val_succ, Fin.val_one] at this; omega
    · congr 1; exact Fin.ext (by have := congr_arg Fin.val heq; simp only [Fin.val_succ] at this; omega)
  intro i j l m hnot
  -- Expand slot 1, slot 2, slot 3, slot 4 via `hvan1` + swaps!
  have h4 : ∀ (i₁ i₂ i₃ : Fin (k + 2)),
      ((i = 0 ∧ (i₁ = 0 ∨ i₁ = 1)) ∨ (∃ t : Fin k, i = t.succ ∧ i₁ = t.succ.succ)) →
      ((j = 0 ∧ (i₂ = 0 ∨ i₂ = 1)) ∨ (∃ t : Fin k, j = t.succ ∧ i₂ = t.succ.succ)) →
      ((l = 0 ∧ (i₃ = 0 ∨ i₃ = 1)) ∨ (∃ t : Fin k, l = t.succ ∧ i₃ = t.succ.succ)) →
      quarticLinSym M (e i₁) (e i₂) (e i₃) (e' m) = 0 := by
    intro i₁ i₂ i₃ hi₁ hi₂ hi₃
    rw [quarticLinSym_swap34, quarticLinSym_swap23, quarticLinSym_swap12]
    apply hvan1 m i₁ i₂ i₃
    intro i₄ hi₄
    apply horth i₄ i₁ i₂ i₃
    rintro ⟨rfl, rfl, rfl⟩
    apply hnot
    exact ⟨hdisj hi₁ hi₂ rfl, hdisj hi₂ hi₃ rfl, (hdisj hi₄ hi₃ rfl).symm⟩
  have h3 : ∀ (i₁ i₂ : Fin (k + 2)),
      ((i = 0 ∧ (i₁ = 0 ∨ i₁ = 1)) ∨ (∃ t : Fin k, i = t.succ ∧ i₁ = t.succ.succ)) →
      ((j = 0 ∧ (i₂ = 0 ∨ i₂ = 1)) ∨ (∃ t : Fin k, j = t.succ ∧ i₂ = t.succ.succ)) →
      quarticLinSym M (e i₁) (e i₂) (e' l) (e' m) = 0 := by
    intro i₁ i₂ hi₁ hi₂
    rcases hexp l with ⟨hl0, hval⟩ | ⟨t, hlt, hval⟩
    · rw [quarticLinSym_swap23, quarticLinSym_swap12, hval, quarticLinSym_add1, quarticLinSym_smul1]
      have ha := h4 i₁ i₂ 0 hi₁ hi₂ (Or.inl ⟨hl0, Or.inl rfl⟩)
      have hb := h4 i₁ i₂ 1 hi₁ hi₂ (Or.inl ⟨hl0, Or.inr rfl⟩)
      rw [quarticLinSym_swap23, quarticLinSym_swap12] at ha hb
      rw [ha, hb]; ring
    · rw [hval]
      exact h4 i₁ i₂ t.succ.succ hi₁ hi₂ (Or.inr ⟨t, hlt, rfl⟩)
  have h2_step : ∀ (i₁ : Fin (k + 2)),
      ((i = 0 ∧ (i₁ = 0 ∨ i₁ = 1)) ∨ (∃ t : Fin k, i = t.succ ∧ i₁ = t.succ.succ)) →
      quarticLinSym M (e i₁) (e' j) (e' l) (e' m) = 0 := by
    intro i₁ hi₁
    rcases hexp j with ⟨hj0, hval⟩ | ⟨t, hjt, hval⟩
    · rw [quarticLinSym_swap12, hval, quarticLinSym_add1, quarticLinSym_smul1]
      have ha := h3 i₁ 0 hi₁ (Or.inl ⟨hj0, Or.inl rfl⟩)
      have hb := h3 i₁ 1 hi₁ (Or.inl ⟨hj0, Or.inr rfl⟩)
      rw [quarticLinSym_swap12] at ha hb
      rw [ha, hb]; ring
    · rw [hval]
      exact h3 i₁ t.succ.succ hi₁ (Or.inr ⟨t, hjt, rfl⟩)
  rcases hexp i with ⟨hi0, hval⟩ | ⟨t, hit, hval⟩
  · change quarticLinSym M (e' i) (e' j) (e' l) (e' m) = 0
    rw [hval, quarticLinSym_add1, quarticLinSym_smul1,
      h2_step 0 (Or.inl ⟨hi0, Or.inl rfl⟩), h2_step 1 (Or.inl ⟨hi0, Or.inr rfl⟩)]
    ring
  · change quarticLinSym M (e' i) (e' j) (e' l) (e' m) = 0
    rw [hval]
    exact h2_step t.succ.succ (Or.inr ⟨t, hit, rfl⟩)

end SymmetryCharacterization

section SkewOrthogonalExtension

/-- List of all `s * (s + 1) / 2` symmetrized degree-2 shifts `quarticQuadSym M (e i) (e j)`
for `0 ≤ i ≤ j < s`. -/
noncomputable def sortedQuadList {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) {s : ℕ} (e : Fin s → V) :
    List (PolarizedQuadForm ℚ_[2] V) :=
  (List.finRange s).flatMap fun i =>
    ((List.finRange s).filter fun j => decide (i.1 ≤ j.1)).map fun j =>
      quarticQuadSym M (e i) (e j)

/-- List of all `s * (s + 1) * (s + 2) / 6` symmetrized degree-1 shifts
`quarticLinSym M (e i) (e j) (e l)` for `0 ≤ i ≤ j ≤ l < s`. -/
noncomputable def sortedLinList {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) {s : ℕ} (e : Fin s → V) :
    List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
  (List.finRange s).flatMap fun i =>
    ((List.finRange s).filter fun j => decide (i.1 ≤ j.1)).flatMap fun j =>
      ((List.finRange s).filter fun l => decide (j.1 ≤ l.1)).map fun l =>
        quarticLinSym M (e i) (e j) (e l)

def sortedQuadCount (s : ℕ) : ℕ :=
  ((List.finRange s).flatMap fun i =>
    (List.finRange s).filter fun j => decide (i.1 ≤ j.1)).length

def sortedLinCount (s : ℕ) : ℕ :=
  ((List.finRange s).flatMap fun i =>
    ((List.finRange s).filter fun j => decide (i.1 ≤ j.1)).flatMap fun j =>
      (List.finRange s).filter fun l => decide (j.1 ≤ l.1)).length

lemma sortedQuadList_length {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) {s : ℕ} (e : Fin s → V) :
    (sortedQuadList M e).length = sortedQuadCount s := by
  simp [sortedQuadList, sortedQuadCount, List.length_flatMap]

lemma sortedLinList_length {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) {s : ℕ} (e : Fin s → V) :
    (sortedLinList M e).length = sortedLinCount s := by
  simp [sortedLinList, sortedLinCount, List.length_flatMap]

/-- Universal subspace extension for `s ≤ 5` vectors and `r₃ ≤ 3` cubic constraints (`r₃ ≤ s`):
since `dyadicCQLBound 3 15 35 = 2216 ≤ 2653`, whenever `2653 < n` there exists a nonzero vector
`v : Fin n → ℚ_[2]` orthogonal to the first `r₃` cubics `quarticCubic M (e i)` and to all
`quarticQuadSym` and `quarticLinSym` functionals of `e`. -/
lemma exists_skew_ext_of_vectors {n s r₃ : ℕ} (hn : 2653 < n)
    (hs : s ≤ 5) (hr₃ : r₃ ≤ 3) (hrs : r₃ ≤ s)
    (M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2]))
    (e : Fin s → (Fin n → ℚ_[2])) :
    ∃ v : Fin n → ℚ_[2], v ≠ 0 ∧
      (∀ i : Fin r₃, cubicEval (quarticCubic M (e ⟨i.1, lt_of_lt_of_le i.2 hrs⟩)) v = 0) ∧
      (∀ i j : Fin s, i.1 ≤ j.1 → quarticQuadSym M (e i) (e j) v = 0) ∧
      (∀ i j l : Fin s, i.1 ≤ j.1 → j.1 ≤ l.1 → quarticLinSym M (e i) (e j) (e l) v = 0) := by
  let V := Fin n → ℚ_[2]
  let C : Fin r₃ → TrilinearForm ℚ_[2] V := fun i =>
    quarticCubic M (e ⟨i.1, lt_of_lt_of_le i.2 hrs⟩)
  let Q_list := sortedQuadList M e
  let Q : Fin Q_list.length → PolarizedQuadForm ℚ_[2] V := fun q => Q_list.get q
  let L_list := sortedLinList M e
  have hbound_le : dyadicCQLBound r₃ Q_list.length L_list.length ≤ 2653 := by
    rw [sortedQuadList_length, sortedLinList_length]
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    have hr_cases : r₃ = 0 ∨ r₃ = 1 ∨ r₃ = 2 ∨ r₃ = 3 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hr_cases with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨v, hv0, hvC, hvQ, hvL⟩ :=
    cubicQuadLinBound_improved_padic_two r₃ Q_list.length L_list.length
      (lt_of_le_of_lt hbound_le hn) C Q L_list (le_refl _)
  refine ⟨v, hv0, hvC, ?_, ?_⟩
  · intro i j hij
    have hmem : quarticQuadSym M (e i) (e j) ∈ Q_list := by
      simp only [Q_list, sortedQuadList, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨i, j, hij, rfl⟩
    obtain ⟨q, hq⟩ := List.mem_iff_get.mp hmem
    have h0 : Q q v = 0 := hvQ q
    change Q_list.get q v = 0 at h0
    rwa [hq] at h0
  · intro i j l hij hjl
    apply hvL (quarticLinSym M (e i) (e j) (e l))
    simp only [L_list, sortedLinList, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨i, j, hij, l, hjl, rfl⟩

/-- Extending a completely orthogonal `s`-tuple (`s ≤ 3`) by one normalized completely orthogonal
vector. -/
lemma extend_completelyOrthogonal_norm {n s : ℕ} (hn : 2653 < n) (hs : s ≤ 3)
    (M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2]))
    (hNoZero : ∀ v : Fin n → ℚ_[2], v ≠ 0 → quarticEval M v ≠ 0)
    {e : Fin s → (Fin n → ℚ_[2])} (horth : IsCompletelyOrthogonal M e) :
    ∃ (v' : Fin n → ℚ_[2]) (l : ℕ) (u : ℤ_[2]),
      l < 4 ∧ ‖u‖ = 1 ∧
      quarticEval M v' = (((2 : ℤ_[2]) ^ l * u : ℤ_[2]) : ℚ_[2]) ∧
      IsCompletelyOrthogonal M (Fin.snoc e v') := by
  obtain ⟨v, hv0, hvC, hvQ, hvL⟩ :=
    exists_skew_ext_of_vectors hn (by omega) hs (le_refl s) M e
  obtain ⟨q, l, u, hl, hu, _, hfv'⟩ := quartic_level_normalize M (hNoZero v hv0)
  let s_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-q)
  let v' := s_q • v
  refine ⟨v', l, u, hl, hu, hfv', ?_⟩
  refine
    { cub := fun i j hij => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj | hj
        · have hi : i.1 < s := lt_trans hij hj
          have heqi : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          have heqj : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          rw [heqi, heqj, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact horth.cub ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
        · have hi : i.1 < s := by omega
          have heqi : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          have heqj : j = Fin.last s := Fin.ext hj
          rw [heqi, heqj, Fin.snoc_castSucc, Fin.snoc_last]
          change cubicEval (quarticCubic M (e ⟨i.1, hi⟩)) (s_q • v) = 0
          rw [cubicEval_smul, hvC ⟨i.1, hi⟩, mul_zero]
      quad := fun i j m hij hjm => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ m.2) with hm | hm
        · have hj : j.1 < s := lt_trans hjm hm
          have hi : i.1 < s := lt_of_le_of_lt hij hj
          have heqi : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          have heqj : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          have heqm : m = Fin.castSucc ⟨m.1, hm⟩ := Fin.ext rfl
          rw [heqi, heqj, heqm, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact horth.quad ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨m.1, hm⟩ hij hjm
        · have hj : j.1 < s := by omega
          have hi : i.1 < s := lt_of_le_of_lt hij hj
          have heqi : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          have heqj : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          have heqm : m = Fin.last s := Fin.ext hm
          rw [heqi, heqj, heqm, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          change quarticQuadSym M (e ⟨i.1, hi⟩) (e ⟨j.1, hj⟩) (s_q • v) = 0
          rw [(quarticQuadSym M _ _).map_smul_sq, hvQ ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij, mul_zero]
      lin := fun i j m t hij hjm hmt => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ t.2) with ht | ht
        · have hm : m.1 < s := lt_trans hmt ht
          have hj : j.1 < s := lt_of_le_of_lt hjm hm
          have hi : i.1 < s := lt_of_le_of_lt hij hj
          have heqi : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          have heqj : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          have heqm : m = Fin.castSucc ⟨m.1, hm⟩ := Fin.ext rfl
          have heqt : t = Fin.castSucc ⟨t.1, ht⟩ := Fin.ext rfl
          rw [heqi, heqj, heqm, heqt, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact horth.lin ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨m.1, hm⟩ ⟨t.1, ht⟩ hij hjm hmt
        · have hm : m.1 < s := by omega
          have hj : j.1 < s := lt_of_le_of_lt hjm hm
          have hi : i.1 < s := lt_of_le_of_lt hij hj
          have heqi : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          have heqj : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          have heqm : m = Fin.castSucc ⟨m.1, hm⟩ := Fin.ext rfl
          have heqt : t = Fin.last s := Fin.ext ht
          rw [heqi, heqj, heqm, heqt, Fin.snoc_castSucc, Fin.snoc_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last]
          change quarticLinSym M (e ⟨i.1, hi⟩) (e ⟨j.1, hj⟩) (e ⟨m.1, hm⟩) (s_q • v) = 0
          rw [map_smul, smul_eq_mul, hvL ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨m.1, hm⟩ hij hjm, mul_zero] }

end SkewOrthogonalExtension

section Stage1Reduction

lemma fin3_inj {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact absurd hij hab
  · exact absurd hij hac
  · exact absurd hij.symm hab
  · exact absurd hij hbc
  · exact absurd hij.symm hac
  · exact absurd hij.symm hbc

lemma fin4_inj {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first
    | exact absurd hij hab | exact absurd hij.symm hab
    | exact absurd hij hac | exact absurd hij.symm hac
    | exact absurd hij had | exact absurd hij.symm had
    | exact absurd hij hbc | exact absurd hij.symm hbc
    | exact absurd hij hbd | exact absurd hij.symm hbd
    | exact absurd hij hcd | exact absurd hij.symm hcd

/-- A normalized completely orthogonal `k`-tuple for a quadrilinear form `M` over `ℚ_[2]`. -/
structure NormOrthTuple {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (k : ℕ) where
  vec : Fin k → V
  lvl : Fin k → ℕ
  unit : Fin k → ℤ_[2]
  lvl_lt : ∀ i : Fin k, lvl i < 4
  unit_norm : ∀ i : Fin k, ‖unit i‖ = 1
  eval_eq : ∀ i : Fin k, quarticEval M (vec i) = (((2 : ℤ_[2]) ^ (lvl i) * (unit i) : ℤ_[2]) : ℚ_[2])
  orth : IsCompletelyOrthogonal M vec

def NormOrthTuple.empty {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) : NormOrthTuple M 0 where
  vec := Fin.elim0
  lvl := Fin.elim0
  unit := Fin.elim0
  lvl_lt i := Fin.elim0 i
  unit_norm i := Fin.elim0 i
  eval_eq i := Fin.elim0 i
  orth :=
    { cub := fun i => Fin.elim0 i
      quad := fun i => Fin.elim0 i
      lin := fun i => Fin.elim0 i }

def NormOrthTuple.reindex {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} {k k' : ℕ} (T : NormOrthTuple M k)
    (f : Fin k' → Fin k) (hf : Function.Injective f) : NormOrthTuple M k' where
  vec := T.vec ∘ f
  lvl := T.lvl ∘ f
  unit := T.unit ∘ f
  lvl_lt i := T.lvl_lt (f i)
  unit_norm i := T.unit_norm (f i)
  eval_eq i := T.eval_eq (f i)
  orth := T.orth.reindex hf

lemma NormOrthTuple.extend {n k : ℕ} (hn : 2653 < n) (hk : k ≤ 3)
    {M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2])}
    (hNoZero : ∀ v : Fin n → ℚ_[2], v ≠ 0 → quarticEval M v ≠ 0)
    (T : NormOrthTuple M k) :
    ∃ T' : NormOrthTuple M (k + 1),
      ∀ i : Fin k, T'.vec i.castSucc = T.vec i ∧ T'.lvl i.castSucc = T.lvl i ∧
        T'.unit i.castSucc = T.unit i := by
  obtain ⟨v', l, u, hl, hu, hfv', horth'⟩ := extend_completelyOrthogonal_norm hn hk M hNoZero T.orth
  refine ⟨
    { vec := Fin.snoc T.vec v'
      lvl := Fin.snoc T.lvl l
      unit := Fin.snoc T.unit u
      lvl_lt := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp [hl]
        · intro j; simp [T.lvl_lt j]
      unit_norm := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp [hu]
        · intro j; simp [T.unit_norm j]
      eval_eq := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · simp [hfv']
        · intro j; simp [T.eval_eq j]
      orth := horth' },
    fun i => by simp⟩

/-- Shifting `M` to `((2 : ℚ_[2]) ^ r) • M` (`r < 4`) shifts every normalized level mod 4 to
`(lvl i + r) % 4`. -/
noncomputable def NormOrthTuple.shiftForm {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} {k : ℕ} (T : NormOrthTuple M k) (r : ℕ) (hr : r < 4) :
    NormOrthTuple (((2 : ℚ_[2]) ^ r) • M) k where
  vec i := if T.lvl i + r < 4 then T.vec i else ((2 : ℚ_[2]) ^ (-1 : ℤ)) • T.vec i
  lvl i := (T.lvl i + r) % 4
  unit := T.unit
  lvl_lt i := Nat.mod_lt _ (by decide)
  unit_norm := T.unit_norm
  eval_eq i := by
    have hsmul_ev : ∀ x : V,
        quarticEval (((2 : ℚ_[2]) ^ r) • M) x = (2 : ℚ_[2]) ^ r * quarticEval M x := by
      intro x; simp only [quarticEval, LinearMap.smul_apply, smul_eq_mul]
    have hl_lt := T.lvl_lt i
    have hev := T.eval_eq i
    have hcoe_ev : (((2 : ℤ_[2]) ^ (T.lvl i) * (T.unit i) : ℤ_[2]) : ℚ_[2]) =
        (2 : ℚ_[2]) ^ (T.lvl i) * (T.unit i : ℚ_[2]) := by norm_cast
    split_ifs with hlt
    · have hmod : (T.lvl i + r) % 4 = T.lvl i + r := Nat.mod_eq_of_lt hlt
      rw [hsmul_ev, hev, hcoe_ev, hmod]
      have hcoe_rhs : (((2 : ℤ_[2]) ^ (T.lvl i + r) * (T.unit i) : ℤ_[2]) : ℚ_[2]) =
          (2 : ℚ_[2]) ^ (T.lvl i + r) * (T.unit i : ℚ_[2]) := by norm_cast
      rw [hcoe_rhs, pow_add]
      ring
    · have hmod : (T.lvl i + r) % 4 = T.lvl i + r - 4 := by omega
      rw [hsmul_ev, quarticEval_smul, hev, hcoe_ev, hmod]
      have hcoe_rhs : (((2 : ℤ_[2]) ^ (T.lvl i + r - 4) * (T.unit i) : ℤ_[2]) : ℚ_[2]) =
          (2 : ℚ_[2]) ^ (T.lvl i + r - 4) * (T.unit i : ℚ_[2]) := by norm_cast
      rw [hcoe_rhs]
      have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
      have hpow_eq : (2 : ℚ_[2]) ^ r * (((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 * (2 : ℚ_[2]) ^ (T.lvl i)) =
          (2 : ℚ_[2]) ^ (T.lvl i + r - 4) := by
        have h16 : (2 : ℚ_[2]) ^ (T.lvl i + r) = (2 : ℚ_[2]) ^ (T.lvl i + r - 4) * 16 := by
          have hexp : T.lvl i + r = (T.lvl i + r - 4) + 4 := by omega
          rw [hexp, pow_add]; norm_num
        have hinv4 : ((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 * 16 = 1 := by
          rw [zpow_neg_one]
          norm_num
        calc (2 : ℚ_[2]) ^ r * (((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 * (2 : ℚ_[2]) ^ (T.lvl i))
            = ((2 : ℚ_[2]) ^ (T.lvl i) * (2 : ℚ_[2]) ^ r) * ((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 := by ring
          _ = (2 : ℚ_[2]) ^ (T.lvl i + r) * ((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 := by rw [← pow_add]
          _ = (2 : ℚ_[2]) ^ (T.lvl i + r - 4) * (((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 * 16) := by
              rw [h16]; ring
          _ = (2 : ℚ_[2]) ^ (T.lvl i + r - 4) := by rw [hinv4, mul_one]
      calc (2 : ℚ_[2]) ^ r * (((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 *
              ((2 : ℚ_[2]) ^ (T.lvl i) * (T.unit i : ℚ_[2])))
          = ((2 : ℚ_[2]) ^ r * (((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 * (2 : ℚ_[2]) ^ (T.lvl i))) *
              (T.unit i : ℚ_[2]) := by ring
        _ = (2 : ℚ_[2]) ^ (T.lvl i + r - 4) * (T.unit i : ℚ_[2]) := by rw [hpow_eq]
  orth := by
    let c : Fin k → ℚ_[2] := fun i => if T.lvl i + r < 4 then 1 else (2 : ℚ_[2]) ^ (-1 : ℤ)
    have heq : (fun i => if T.lvl i + r < 4 then T.vec i else ((2 : ℚ_[2]) ^ (-1 : ℤ)) • T.vec i) =
        (fun i => c i • T.vec i) := by
      funext i; dsimp [c]; split_ifs <;> simp
    rw [heq]
    exact (T.orth.smul_each c).smul_form ((2 : ℚ_[2]) ^ r)

/-- `HasBaseTriple012 M` asserts that some dyadic shift `((2 : ℚ_[2]) ^ r) • M` (`r < 4`) admits
a normalized completely orthogonal triple `B` of exact levels `(0, 1, 2)`. -/
def HasBaseTriple012 {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) : Prop :=
  ∃ (r : ℕ), r < 4 ∧
    ∃ B : NormOrthTuple (((2 : ℚ_[2]) ^ r) • M) 3,
      B.lvl 0 = 0 ∧ B.lvl 1 = 1 ∧ B.lvl 2 = 2

lemma hNoZero_smul_pow {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ v : V, v ≠ 0 → quarticEval M v ≠ 0) (r : ℕ) :
    ∀ v : V, v ≠ 0 → quarticEval (((2 : ℚ_[2]) ^ r) • M) v ≠ 0 := by
  intro v hv
  have h2 : (2 : ℚ_[2]) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hev : quarticEval (((2 : ℚ_[2]) ^ r) • M) v = (2 : ℚ_[2]) ^ r * quarticEval M v := by
    simp only [quarticEval, LinearMap.smul_apply, smul_eq_mul]
  rw [hev]
  exact mul_ne_zero h2 (hNoZero v hv)

lemma hasBaseTriple012_of_shift {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} {s : ℕ} (hs : s < 4)
    (h : HasBaseTriple012 (((2 : ℚ_[2]) ^ s) • M)) :
    HasBaseTriple012 M := by
  obtain ⟨r, hr, ⟨bv, bl, bu, hlt_b, hun_b, hev_b, horth_b⟩, h0, h1, h2⟩ := h
  dsimp at h0 h1 h2
  have hM_eq : ((2 : ℚ_[2]) ^ r) • (((2 : ℚ_[2]) ^ s) • M) =
      ((2 : ℚ_[2]) ^ (r + s)) • M := by
    rw [smul_smul, ← pow_add]
  rw [hM_eq] at hev_b horth_b
  by_cases hlt : r + s < 4
  · exact ⟨r + s, hlt, ⟨bv, bl, bu, hlt_b, hun_b, hev_b, horth_b⟩, h0, h1, h2⟩
  · let t : ℕ := r + s - 4
    have ht : t < 4 := by omega
    refine ⟨t, ht, ?_⟩
    let c : Fin 3 → ℚ_[2] := fun _ => 2
    have hpow_rs : (2 : ℚ_[2]) ^ t * (2 : ℚ_[2]) ^ 4 = (2 : ℚ_[2]) ^ (r + s) := by
      rw [← pow_add]; congr 1; omega
    have horth_M : IsCompletelyOrthogonal M bv := by
      have hinv : (((2 : ℚ_[2]) ^ (r + s))⁻¹) • (((2 : ℚ_[2]) ^ (r + s)) • M) = M := by
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero (r + s) (by norm_num)), one_smul]
      rw [← hinv]
      exact horth_b.smul_form _
    refine ⟨
      { vec := fun i => c i • bv i
        lvl := bl
        unit := bu
        lvl_lt := hlt_b
        unit_norm := hun_b
        eval_eq := fun i => by
          have hevB := hev_b i
          have h1 : quarticEval (((2 : ℚ_[2]) ^ t) • M) (c i • bv i) =
              ((2 : ℚ_[2]) ^ t * (2 : ℚ_[2]) ^ 4) * quarticEval M (bv i) := by
            rw [quarticEval_smul]
            simp only [c, quarticEval, LinearMap.smul_apply, smul_eq_mul]
            ring
          have h2_ev : quarticEval (((2 : ℚ_[2]) ^ (r + s)) • M) (bv i) =
              (2 : ℚ_[2]) ^ (r + s) * quarticEval M (bv i) := by
            simp only [quarticEval, LinearMap.smul_apply, smul_eq_mul]
          rw [h1, hpow_rs, ← h2_ev, hevB]
        orth := (horth_M.smul_each c).smul_form ((2 : ℚ_[2]) ^ t) },
      h0, h1, h2⟩

/-- Any completely orthogonal triple with three pairwise-distinct levels shifts and permutes to a
base triple of levels `(0, 1, 2)`. -/
lemma finish_of_three_distinct {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} (T : NormOrthTuple M 3)
    (h01 : T.lvl 0 ≠ T.lvl 1) (h02 : T.lvl 0 ≠ T.lvl 2) (h12 : T.lvl 1 ≠ T.lvl 2) :
    HasBaseTriple012 M := by
  let r : ℕ := (1 + (T.lvl 0 + T.lvl 1 + T.lvl 2)) % 4
  have hr : r < 4 := Nat.mod_lt _ (by decide)
  let T' := T.shiftForm r hr
  have hex_perm : ∃ i₀ i₁ i₂ : Fin 3,
      i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      T'.lvl i₀ = 0 ∧ T'.lvl i₁ = 1 ∧ T'.lvl i₂ = 2 := by
    have hhit : ∀ k < 3, ∃ a : Fin 3, (T.lvl a + r) % 4 = k := by
      intro k hk
      have hl0 := T.lvl_lt 0
      have hl1 := T.lvl_lt 1
      have hl2 := T.lvl_lt 2
      have harith : ∀ (x y z : ℕ), x < 4 → y < 4 → z < 4 →
          x ≠ y → x ≠ z → y ≠ z →
          (x + (1 + (x + y + z)) % 4) % 4 = k ∨
          (y + (1 + (x + y + z)) % 4) % 4 = k ∨
          (z + (1 + (x + y + z)) % 4) % 4 = k := by
        intro x y z hx hy hz hxy hxz hyz
        have hxc : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        have hyc : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
        have hzc : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
        have hkc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hxc with rfl | rfl | rfl | rfl <;>
          rcases hyc with rfl | rfl | rfl | rfl <;>
          rcases hzc with rfl | rfl | rfl | rfl <;>
          rcases hkc with rfl | rfl | rfl <;> omega
      rcases harith (T.lvl 0) (T.lvl 1) (T.lvl 2) hl0 hl1 hl2 h01 h02 h12 with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    obtain ⟨i₀, hi₀⟩ := hhit 0 (by decide)
    obtain ⟨i₁, hi₁⟩ := hhit 1 (by decide)
    obtain ⟨i₂, hi₂⟩ := hhit 2 (by decide)
    have hT' : ∀ i : Fin 3, T'.lvl i = (T.lvl i + r) % 4 := fun _ => rfl
    rw [← hT' i₀] at hi₀; rw [← hT' i₁] at hi₁; rw [← hT' i₂] at hi₂
    refine ⟨i₀, i₁, i₂, ?_, ?_, ?_, hi₀, hi₁, hi₂⟩
    · intro h; rw [h, hi₁] at hi₀; exact absurd hi₀ (by decide)
    · intro h; rw [h, hi₂] at hi₀; exact absurd hi₀ (by decide)
    · intro h; rw [h, hi₂] at hi₁; exact absurd hi₁ (by decide)
  rcases hex_perm with ⟨i₀, i₁, i₂, hne01, hne02, hne12, hv0, hv1, hv2⟩
  exact ⟨r, hr, T'.reindex ![i₀, i₁, i₂] (fin3_inj hne01 hne02 hne12), hv0, hv1, hv2⟩

/-- **Equal-Level Triple Contraction**:
given `T : NormOrthTuple M (k + 3)` whose first three vectors have the same level `l < 4`,
two of `{T.vec 0, T.vec 1, T.vec 2}` have odd units congruent mod 4, so their sum normalizes to a
vector of exact level `(l + 1) % 4`, producing a `NormOrthTuple M (k + 2)` with levels
`((l + 1) % 4, l, T.lvl 3, …)`. -/
lemma contract_equal_triple {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} {k l : ℕ} (hl : l < 4)
    (T : NormOrthTuple M (k + 3))
    (hl0 : T.lvl 0 = l) (hl1 : T.lvl 1 = l) (hl2 : T.lvl 2 = l) :
    ∃ T' : NormOrthTuple M (k + 2),
      T'.lvl 0 = (l + 1) % 4 ∧ T'.lvl 1 = l ∧
      ∀ t : Fin k, T'.lvl t.succ.succ = T.lvl t.succ.succ.succ := by
  have hpair : ∃ (a b c : Fin 3),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∃ u_sum : ℤ_[2], ‖u_sum‖ = 1 ∧
        T.unit ⟨a.1, by omega⟩ + T.unit ⟨b.1, by omega⟩ = 2 * u_sum := by
    have hm0 := dyadic_unit_mod4_cases (T.unit 0) (T.unit_norm 0)
    have hm1 := dyadic_unit_mod4_cases (T.unit 1) (T.unit_norm 1)
    have hm2 := dyadic_unit_mod4_cases (T.unit 2) (T.unit_norm 2)
    have h11 : ∀ {x y : ℤ_[2]} {kx ky : ℤ_[2]},
        x = 1 + 4 * kx → y = 1 + 4 * ky →
        ∃ u : ℤ_[2], ‖u‖ = 1 ∧ x + y = 2 * u := by
      intro x y kx ky hx hy
      refine ⟨1 + 2 * (kx + ky), (dyadic_unit_iff_odd _).mpr ⟨kx + ky, rfl⟩, ?_⟩
      rw [hx, hy]; ring
    have h33 : ∀ {x y : ℤ_[2]} {kx ky : ℤ_[2]},
        x = 3 + 4 * kx → y = 3 + 4 * ky →
        ∃ u : ℤ_[2], ‖u‖ = 1 ∧ x + y = 2 * u := by
      intro x y kx ky hx hy
      refine ⟨1 + 2 * (kx + ky + 1), (dyadic_unit_iff_odd _).mpr ⟨kx + ky + 1, by ring⟩, ?_⟩
      rw [hx, hy]; ring
    rcases hm0 with ⟨k0, hk0⟩ | ⟨k0, hk0⟩ <;>
      rcases hm1 with ⟨k1, hk1⟩ | ⟨k1, hk1⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h11 hk0 hk1⟩
    · rcases hm2 with ⟨k2, hk2⟩ | ⟨k2, hk2⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h11 hk0 hk2⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h33 hk1 hk2⟩
    · rcases hm2 with ⟨k2, hk2⟩ | ⟨k2, hk2⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h11 hk1 hk2⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h33 hk0 hk2⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h33 hk0 hk1⟩
  rcases hpair with ⟨a, b, c, hab, hac, hbc, u_sum, hu_sum, hsum_eq⟩
  let f3 : Fin 3 → Fin 3 := ![a, b, c]
  have hf3 : Function.Injective f3 := fin3_inj hab hac hbc
  let perm : Fin (k + 3) → Fin (k + 3) := fun i =>
    if h : i.1 < 3 then
      ⟨(f3 ⟨i.1, h⟩).1, by omega⟩
    else i
  have hperm_inj : Function.Injective perm := by
    intro i j hij
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
    · have hval := congr_arg Fin.val hij
      simp only [perm, hi, hj, ↓reduceDIte] at hval
      have h3 : f3 ⟨i.1, hi⟩ = f3 ⟨j.1, hj⟩ := Fin.ext hval
      have hij' : (⟨i.1, hi⟩ : Fin 3) = ⟨j.1, hj⟩ := hf3 h3
      have hij_val : i.1 = j.1 := congr_arg (@Fin.val 3) hij'
      exact Fin.ext hij_val
    · exfalso
      have hval := congr_arg Fin.val hij
      simp only [perm, hi, hj, ↓reduceDIte] at hval
      have hlt3 : (f3 ⟨i.1, hi⟩).1 < 3 := (f3 ⟨i.1, hi⟩).2
      omega
    · exfalso
      have hval := congr_arg Fin.val hij
      simp only [perm, hi, hj, ↓reduceDIte] at hval
      have hlt3 : (f3 ⟨j.1, hj⟩).1 < 3 := (f3 ⟨j.1, hj⟩).2
      omega
    · simp only [perm, hi, hj, ↓reduceDIte] at hij
      exact hij
  let Tp := T.reindex perm hperm_inj
  have hTp_orth1 := Tp.orth.contract01 (1 : ℚ_[2])
  have hTp_lvl : ∀ r3 : Fin 3, T.lvl ⟨r3.1, by omega⟩ = l := by
    intro r3
    fin_cases r3
    · exact hl0
    · exact hl1
    · exact hl2
  have hTp0_ev : quarticEval M (Tp.vec 0) =
      (((2 : ℤ_[2]) ^ l * T.unit ⟨a.1, by omega⟩ : ℤ_[2]) : ℚ_[2]) := by
    have : Tp.vec 0 = T.vec ⟨a.1, by omega⟩ := rfl
    rw [this, T.eval_eq, hTp_lvl a]
  have hTp1_ev : quarticEval M (Tp.vec 1) =
      (((2 : ℤ_[2]) ^ l * T.unit ⟨b.1, by omega⟩ : ℤ_[2]) : ℚ_[2]) := by
    have : Tp.vec 1 = T.vec ⟨b.1, by omega⟩ := rfl
    rw [this, T.eval_eq, hTp_lvl b]
  have hsum_ev : quarticEval M (Tp.vec 0 + (1 : ℚ_[2]) • Tp.vec 1) =
      (((2 : ℤ_[2]) ^ (l + 1) * u_sum : ℤ_[2]) : ℚ_[2]) := by
    have h2 : (2 : ℚ_[2]) ≠ 0 := by norm_num
    have h6 : (6 : ℚ_[2]) ≠ 0 := by norm_num
    have hlin01 : quarticLin M (Tp.vec 0) (Tp.vec 0) (Tp.vec 0) (Tp.vec 1) = 0 := by
      have h := Tp.orth.lin 0 0 0 1 (le_refl _) (le_refl _) (by decide : (0 : ℕ) < 1)
      rw [quarticLinSym_self] at h
      exact (mul_eq_zero.mp h).resolve_left h6
    have hquad01 : quarticQuad M (Tp.vec 0) (Tp.vec 0) (Tp.vec 1) = 0 := by
      have h := Tp.orth.quad 0 0 1 (le_refl _) (by decide : (0 : ℕ) < 1)
      rw [quarticQuadSym_self] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    have hcub01 : cubicEval (quarticCubic M (Tp.vec 0)) (Tp.vec 1) = 0 :=
      Tp.orth.cub 0 1 (by decide : (0 : ℕ) < 1)
    have h1s : Tp.vec 0 + (1 : ℚ_[2]) • Tp.vec 1 =
        (1 : ℚ_[2]) • Tp.vec 0 + (1 : ℚ_[2]) • Tp.vec 1 := by simp
    rw [h1s, quarticEval_orth_pair M hlin01 hquad01 hcub01 1 1, one_pow, one_mul, one_mul,
      hTp0_ev, hTp1_ev]
    have hz : (2 : ℤ_[2]) ^ l * T.unit ⟨a.1, by omega⟩ +
        (2 : ℤ_[2]) ^ l * T.unit ⟨b.1, by omega⟩ = (2 : ℤ_[2]) ^ (l + 1) * u_sum := by
      calc (2 : ℤ_[2]) ^ l * T.unit ⟨a.1, by omega⟩ + (2 : ℤ_[2]) ^ l * T.unit ⟨b.1, by omega⟩
          = (2 : ℤ_[2]) ^ l * (T.unit ⟨a.1, by omega⟩ + T.unit ⟨b.1, by omega⟩) := by ring
        _ = (2 : ℤ_[2]) ^ (l + 1) * u_sum := by rw [hsum_eq, pow_succ]; ring
    rw [← PadicInt.coe_add, hz]
  let scale0 : ℚ_[2] := if l < 3 then 1 else (2 : ℚ_[2]) ^ (-1 : ℤ)
  let raw_vec : Fin (k + 2) → V :=
    Fin.cons (Tp.vec 0 + (1 : ℚ_[2]) • Tp.vec 1) (fun t : Fin (k + 1) => Tp.vec t.succ.succ)
  let sc_fun : Fin (k + 2) → ℚ_[2] := Fin.cons scale0 (fun _ => 1)
  refine ⟨
    { vec := fun i => sc_fun i • raw_vec i
      lvl := Fin.cons ((l + 1) % 4) (fun t : Fin (k + 1) => Tp.lvl t.succ.succ)
      unit := Fin.cons u_sum (fun t : Fin (k + 1) => Tp.unit t.succ.succ)
      lvl_lt := Fin.cases (Nat.mod_lt _ (by decide)) (fun t => Tp.lvl_lt t.succ.succ)
      unit_norm := Fin.cases hu_sum (fun t => Tp.unit_norm t.succ.succ)
      eval_eq := fun i => by
        refine Fin.cases ?_ ?_ i
        · simp only [sc_fun, raw_vec, Fin.cons_zero]
          dsimp only [scale0]
          split_ifs with hlt3
          · have hmod : (l + 1) % 4 = l + 1 := Nat.mod_eq_of_lt (by omega)
            rw [one_smul, hmod, hsum_ev]
          · have hl3 : l = 3 := by omega
            subst hl3
            rw [quarticEval_smul, hsum_ev]
            change ((2 : ℚ_[2]) ^ (-1 : ℤ)) ^ 4 * (((2 : ℤ_[2]) ^ 4 * u_sum : ℤ_[2]) : ℚ_[2]) =
              (((2 : ℤ_[2]) ^ 0 * u_sum : ℤ_[2]) : ℚ_[2])
            have hc1 : (((2 : ℤ_[2]) ^ 4 * u_sum : ℤ_[2]) : ℚ_[2]) = 16 * (u_sum : ℚ_[2]) := by
              have : (2 : ℤ_[2]) ^ 4 * u_sum = 16 * u_sum := by ring
              rw [this]; norm_cast
            have hc2 : (((2 : ℤ_[2]) ^ 0 * u_sum : ℤ_[2]) : ℚ_[2]) = (u_sum : ℚ_[2]) := by simp
            rw [hc1, hc2, zpow_neg_one]
            ring
        · intro t
          simp only [sc_fun, raw_vec, Fin.cons_succ, one_smul]
          exact Tp.eval_eq t.succ.succ
      orth := hTp_orth1.smul_each sc_fun },
    rfl, ?_, ?_⟩
  · change Tp.lvl 2 = l
    have : Tp.lvl 2 = T.lvl ⟨c.1, by omega⟩ := rfl
    rw [this, hTp_lvl c]
  · intro t
    show T.lvl (if h : t.succ.succ.succ.1 < 3 then ⟨(f3 ⟨t.succ.succ.succ.1, h⟩).1, _⟩ else t.succ.succ.succ) =
      T.lvl t.succ.succ.succ
    have hnot : ¬ (t.succ.succ.succ.1 < 3) := by
      simp only [Fin.val_succ]; omega
    split_ifs
    rfl

/-- Helper: given `T₄ : NormOrthTuple M 4` and a vector `v` from `exists_skew_ext_of_vectors`
(`s = 4, r₃ = 3`), any nonzero combination `w = a • T₄.vec 3 + b • v` with normalized value
`quarticEval M w = 2^l * u` (`l < 4`, `‖u‖ = 1`) replaces slot 3 of `T₄` while preserving complete
orthogonality against `(T₄.vec 0, T₄.vec 1, T₄.vec 2)`. -/
lemma normOrth4_replace_last {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} (T₄ : NormOrthTuple M 4) {v : V}
    (hvC : ∀ i : Fin 3, cubicEval (quarticCubic M (T₄.vec ⟨i.1, by omega⟩)) v = 0)
    (hvQ : ∀ i j : Fin 4, i.1 ≤ j.1 → quarticQuadSym M (T₄.vec i) (T₄.vec j) v = 0)
    (hvL : ∀ i j l : Fin 4, i.1 ≤ j.1 → j.1 ≤ l.1 →
      quarticLinSym M (T₄.vec i) (T₄.vec j) (T₄.vec l) v = 0)
    (a b : ℚ_[2]) {l_w : ℕ} {u_w : ℤ_[2]} (hl_w : l_w < 4) (hu_w : ‖u_w‖ = 1)
    (hw_ev : quarticEval M (a • T₄.vec 3 + b • v) =
      (((2 : ℤ_[2]) ^ l_w * u_w : ℤ_[2]) : ℚ_[2])) :
    ∃ T₄' : NormOrthTuple M 4,
      (∀ i : Fin 3, T₄'.vec ⟨i.1, by omega⟩ = T₄.vec ⟨i.1, by omega⟩ ∧
        T₄'.lvl ⟨i.1, by omega⟩ = T₄.lvl ⟨i.1, by omega⟩ ∧
        T₄'.unit ⟨i.1, by omega⟩ = T₄.unit ⟨i.1, by omega⟩) ∧
      T₄'.vec 3 = a • T₄.vec 3 + b • v ∧ T₄'.lvl 3 = l_w ∧ T₄'.unit 3 = u_w := by
  let w := a • T₄.vec 3 + b • v
  let l' : Fin 4 → ℕ := Fin.snoc (fun i : Fin 3 => T₄.lvl ⟨i.1, by omega⟩) l_w
  let u' : Fin 4 → ℤ_[2] := Fin.snoc (fun i : Fin 3 => T₄.unit ⟨i.1, by omega⟩) u_w
  let e' : Fin 4 → V := Fin.snoc (fun i : Fin 3 => T₄.vec ⟨i.1, by omega⟩) w
  have he'_lt : ∀ (idx : Fin 4) (h : idx.1 < 3), e' idx = T₄.vec ⟨idx.1, by omega⟩ := by
    intro idx h
    have heq : idx = Fin.castSucc ⟨idx.1, h⟩ := Fin.ext rfl
    exact (congr_arg e' heq).trans (Fin.snoc_castSucc _ _ ⟨idx.1, h⟩)
  have he'_last : ∀ (idx : Fin 4), idx.1 = 3 → e' idx = w := by
    intro idx h
    have heq : idx = Fin.last 3 := Fin.ext h
    exact (congr_arg e' heq).trans (Fin.snoc_last _ _)
  have horth' : IsCompletelyOrthogonal M e' :=
    { cub := fun i j hij => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj | hj
        · have hi : i.1 < 3 := lt_trans hij hj
          rw [he'_lt i hi, he'_lt j hj]
          exact T₄.orth.cub ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij
        · have hi : i.1 < 3 := by omega
          rw [he'_lt i hi, he'_last j hj]
          let Ci := quarticCubic M (T₄.vec ⟨i.1, by omega⟩)
          change cubicEval Ci (a • T₄.vec 3 + b • v) = 0
          have hlin_c : cubicLin Ci (T₄.vec 3) (T₄.vec 3) v = 0 := by
            have h := hvL ⟨i.1, by omega⟩ 3 3 (le_of_lt hi) (le_refl _)
            rw [quarticLinSym_two_eq_two_cubicLin] at h
            exact (mul_eq_zero.mp h).resolve_left (by norm_num)
          have hquad_c : cubicQuad Ci (T₄.vec 3) v = 0 := by
            have h := hvQ ⟨i.1, by omega⟩ 3 (le_of_lt hi)
            rwa [quarticQuadSym_eq_cubicQuad] at h
          rw [cubicEval_comb_of_orth Ci hlin_c hquad_c a b,
            T₄.orth.cub ⟨i.1, by omega⟩ 3 hi, hvC ⟨i.1, hi⟩]
          ring
      quad := fun i j m hij hjm => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ m.2) with hm | hm
        · have hj : j.1 < 3 := lt_trans hjm hm
          have hi : i.1 < 3 := lt_of_le_of_lt hij hj
          rw [he'_lt i hi, he'_lt j hj, he'_lt m hm]
          exact T₄.orth.quad ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨m.1, by omega⟩ hij hjm
        · have hj : j.1 < 3 := by omega
          have hi : i.1 < 3 := lt_of_le_of_lt hij hj
          rw [he'_lt i hi, he'_lt j hj, he'_last m hm]
          let Qij := quarticQuadSym M (T₄.vec ⟨i.1, by omega⟩) (T₄.vec ⟨j.1, by omega⟩)
          change Qij (a • T₄.vec 3 + b • v) = 0
          rw [Qij.map_add_polar, Qij.map_smul_sq, Qij.map_smul_sq]
          have hpol : Qij.polar (a • T₄.vec 3) (b • v) = 0 := by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            rw [show Qij.polar (T₄.vec 3) v = 0 by
              change (quarticQuadSym M _ _).polar (T₄.vec 3) v = 0
              rw [quarticQuadSym_polar_eq]
              exact hvL ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ 3 hij (le_of_lt hj)]
            ring
          rw [hpol, T₄.orth.quad ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ 3 hij hj,
            hvQ ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ hij]
          ring
      lin := fun i j m t hij hjm hmt => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ t.2) with ht | ht
        · have hm : m.1 < 3 := lt_trans hmt ht
          have hj : j.1 < 3 := lt_of_le_of_lt hjm hm
          have hi : i.1 < 3 := lt_of_le_of_lt hij hj
          rw [he'_lt i hi, he'_lt j hj, he'_lt m hm, he'_lt t ht]
          exact T₄.orth.lin ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨m.1, by omega⟩ ⟨t.1, by omega⟩
            hij hjm hmt
        · have hm : m.1 < 3 := by omega
          have hj : j.1 < 3 := lt_of_le_of_lt hjm hm
          have hi : i.1 < 3 := lt_of_le_of_lt hij hj
          rw [he'_lt i hi, he'_lt j hj, he'_lt m hm, he'_last t ht]
          change quarticLinSym M (T₄.vec ⟨i.1, by omega⟩) (T₄.vec ⟨j.1, by omega⟩)
            (T₄.vec ⟨m.1, by omega⟩) (a • T₄.vec 3 + b • v) = 0
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
            T₄.orth.lin ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨m.1, by omega⟩ 3 hij hjm hm,
            hvL ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ⟨m.1, by omega⟩ hij hjm]
          ring }
  have h3_last : (3 : Fin 4) = Fin.last 3 := Fin.ext rfl
  refine ⟨
    { vec := e'
      lvl := l'
      unit := u'
      lvl_lt := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · dsimp only [l']; rw [Fin.snoc_last]; exact hl_w
        · intro j; dsimp only [l']; rw [Fin.snoc_castSucc]; exact T₄.lvl_lt ⟨j.1, by omega⟩
      unit_norm := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · dsimp only [u']; rw [Fin.snoc_last]; exact hu_w
        · intro j; dsimp only [u']; rw [Fin.snoc_castSucc]; exact T₄.unit_norm ⟨j.1, by omega⟩
      eval_eq := fun i => by
        refine Fin.lastCases ?_ ?_ i
        · dsimp only [e', l', u']; rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]; exact hw_ev
        · intro j
          dsimp only [e', l', u']
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact T₄.eval_eq ⟨j.1, by omega⟩
      orth := horth' },
    fun i => ?_,
    he'_last 3 rfl,
    (congr_arg l' h3_last).trans (Fin.snoc_last _ _),
    (congr_arg u' h3_last).trans (Fin.snoc_last _ _)⟩
  have heq : (⟨i.1, by omega⟩ : Fin 4) = i.castSucc := Fin.ext rfl
  exact ⟨he'_lt ⟨i.1, by omega⟩ i.2,
    (congr_arg l' heq).trans (Fin.snoc_castSucc _ _ i),
    (congr_arg u' heq).trans (Fin.snoc_castSucc _ _ i)⟩

/-- Helper: 3-vector evaluation and nonvanishing on `(T₄.vec idx0, T₄.vec 3, v)` (`idx0 < 3`)
for `v` produced by `exists_skew_ext_of_vectors` (`s = 4, r₃ = 3`). -/
lemma eval_and_ne_zero_skew_triple {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (_hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (T₄ : NormOrthTuple M 4) {v : V} (hv_nz : quarticEval M v ≠ 0)
    (hvC : ∀ i : Fin 3, cubicEval (quarticCubic M (T₄.vec ⟨i.1, by omega⟩)) v = 0)
    (hvQ : ∀ i j : Fin 4, i.1 ≤ j.1 → quarticQuadSym M (T₄.vec i) (T₄.vec j) v = 0)
    (hvL : ∀ i j l : Fin 4, i.1 ≤ j.1 → j.1 ≤ l.1 →
      quarticLinSym M (T₄.vec i) (T₄.vec j) (T₄.vec l) v = 0)
    (idx0 : Fin 3) (x₀ x₃ x₄ : ℚ_[2]) (hnot0 : x₃ ≠ 0 ∨ x₄ ≠ 0) :
    (x₀ • T₄.vec ⟨idx0.1, by omega⟩ + x₃ • T₄.vec 3 + x₄ • v ≠ 0) ∧
    quarticEval M (x₀ • T₄.vec ⟨idx0.1, by omega⟩ + x₃ • T₄.vec 3 + x₄ • v) =
      x₀ ^ 4 * quarticEval M (T₄.vec ⟨idx0.1, by omega⟩) +
        x₃ ^ 4 * quarticEval M (T₄.vec 3) +
        x₃ * x₄ ^ 3 * cubicEval (quarticCubic M (T₄.vec 3)) v +
        x₄ ^ 4 * quarticEval M v := by
  let b0 := T₄.vec ⟨idx0.1, by omega⟩
  let b3 := T₄.vec 3
  have hb0_nz : quarticEval M b0 ≠ 0 := by
    intro h0
    have hev := T₄.eval_eq ⟨idx0.1, by omega⟩
    change quarticEval M b0 = _ at hev
    rw [h0] at hev
    have hz : ((2 : ℤ_[2]) ^ (T₄.lvl ⟨idx0.1, by omega⟩) *
        T₄.unit ⟨idx0.1, by omega⟩ : ℤ_[2]) = 0 := Subtype.ext hev.symm
    have hn : ‖((2 : ℤ_[2]) ^ (T₄.lvl ⟨idx0.1, by omega⟩) *
        T₄.unit ⟨idx0.1, by omega⟩ : ℤ_[2])‖ =
        (1 / 2 : ℝ) ^ (T₄.lvl ⟨idx0.1, by omega⟩) := by
      rw [norm_mul, norm_pow, dyadic_norm_two_int, T₄.unit_norm, mul_one]
    rw [hz, norm_zero] at hn
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (T₄.lvl ⟨idx0.1, by omega⟩) := by positivity
    linarith
  have hb3_nz : quarticEval M b3 ≠ 0 := by
    intro h0
    have hev := T₄.eval_eq 3
    change quarticEval M b3 = _ at hev
    rw [h0] at hev
    have hz : ((2 : ℤ_[2]) ^ (T₄.lvl 3) * T₄.unit 3 : ℤ_[2]) = 0 := Subtype.ext hev.symm
    have hn : ‖((2 : ℤ_[2]) ^ (T₄.lvl 3) * T₄.unit 3 : ℤ_[2])‖ =
        (1 / 2 : ℝ) ^ (T₄.lvl 3) := by
      rw [norm_mul, norm_pow, dyadic_norm_two_int, T₄.unit_norm, mul_one]
    rw [hz, norm_zero] at hn
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (T₄.lvl 3) := by positivity
    linarith
  have hlin3v : quarticLin M b3 b3 b3 v = 0 := by
    have h := hvL 3 3 3 (le_refl _) (le_refl _)
    rw [quarticLinSym_self] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have hquad3v : quarticQuad M b3 b3 v = 0 := by
    have h := hvQ 3 3 (le_refl _)
    rw [quarticQuadSym_self] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  constructor
  · intro hzero
    let e3 : Fin 3 → V := ![b0, b3, v]
    have hli := linearIndependent_of_quarticLinSym_zero M e3
      (fun i => by
        fin_cases i
        · exact hb0_nz
        · exact hb3_nz
        · exact hv_nz)
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd hij (by decide)
        · exact T₄.orth.lin ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ 3
            (le_refl _) (le_refl _) idx0.2
        · exact hvL ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩
            (le_refl _) (le_refl _)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact hvL 3 3 3 (le_refl _) (le_refl _)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide))
      ![x₀, x₃, x₄]
      (by simpa [Fin.sum_univ_three, e3, add_assoc] using hzero)
    rcases hnot0 with hx3 | hx4
    · exact hx3 (hli 1)
    · exact hx4 (hli 2)
  · -- Split `(x₀ • b0) + (x₃ • b3 + x₄ • v)` via `quarticEval_add_of_span_orth` (`s = 1`)!
    let w := x₃ • b3 + x₄ • v
    have hsplit : quarticEval M ((∑ _i : Fin 1, x₀ • b0) + w) =
        quarticEval M (∑ _i : Fin 1, x₀ • b0) + quarticEval M w := by
      apply quarticEval_add_of_span_orth M (fun _ : Fin 1 => b0) (fun _ => x₀) w
      · intro _
        let C0 := quarticCubic M b0
        have hl : cubicLin C0 b3 b3 v = 0 := by
          have h := hvL ⟨idx0.1, by omega⟩ 3 3 (le_of_lt idx0.2) (le_refl _)
          rw [quarticLinSym_two_eq_two_cubicLin] at h
          exact (mul_eq_zero.mp h).resolve_left (by norm_num)
        have hq : cubicQuad C0 b3 v = 0 := by
          have h := hvQ ⟨idx0.1, by omega⟩ 3 (le_of_lt idx0.2)
          rwa [quarticQuadSym_eq_cubicQuad] at h
        rw [cubicEval_comb_of_orth C0 hl hq x₃ x₄,
          T₄.orth.cub ⟨idx0.1, by omega⟩ 3 idx0.2, hvC idx0]
        ring
      · intro _ _ _
        let Q00 := quarticQuadSym M b0 b0
        change Q00 (x₃ • b3 + x₄ • v) = 0
        rw [Q00.map_add_polar, Q00.map_smul_sq, Q00.map_smul_sq]
        have hp : Q00.polar (x₃ • b3) (x₄ • v) = 0 := by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [show Q00.polar b3 v = 0 by
            change (quarticQuadSym M b0 b0).polar b3 v = 0
            rw [quarticQuadSym_polar_eq]
            exact hvL ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ 3 (le_refl _) (le_of_lt idx0.2)]
          ring
        rw [hp, T₄.orth.quad ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ 3 (le_refl _) idx0.2,
          hvQ ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ (le_refl _)]
        ring
      · intro _ _ _ _ _
        change quarticLinSym M b0 b0 b0 (x₃ • b3 + x₄ • v) = 0
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          T₄.orth.lin ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ 3
            (le_refl _) (le_refl _) idx0.2,
          hvL ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ ⟨idx0.1, by omega⟩ (le_refl _) (le_refl _)]
        ring
    simp only [Fin.sum_univ_one] at hsplit
    rw [add_assoc, hsplit, quarticEval_smul, quarticEval_skew_pair M hlin3v hquad3v x₃ x₄]
    ring

/-- Resolving `NormOrthTuple M 3` of levels `(0, 1, 1)` to `HasBaseTriple012 M`. -/
lemma resolve_011 {n : ℕ} (hn : 2653 < n)
    {M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2])}
    (hNoZero : ∀ x : Fin n → ℚ_[2], x ≠ 0 → quarticEval M x ≠ 0)
    (T₃ : NormOrthTuple M 3)
    (hl0 : T₃.lvl 0 = 0) (hl1 : T₃.lvl 1 = 1) (hl2 : T₃.lvl 2 = 1) :
    HasBaseTriple012 M := by
  obtain ⟨T₄, hT₄⟩ := T₃.extend hn (le_refl 3) hNoZero
  have h4_0 : T₄.lvl 0 = 0 := (hT₄ 0).2.1.trans hl0
  have h4_1 : T₄.lvl 1 = 1 := (hT₄ 1).2.1.trans hl1
  have h4_2 : T₄.lvl 2 = 1 := (hT₄ 2).2.1.trans hl2
  have hl3_lt := T₄.lvl_lt 3
  have hl3_cases : T₄.lvl 3 = 0 ∨ T₄.lvl 3 = 1 ∨ T₄.lvl 3 = 2 ∨ T₄.lvl 3 = 3 := by omega
  -- Helper finishing any `NormOrthTuple M 4` whose first 3 levels are `(0, 1, 1)` and 4th level `≥ 1`:
  have hfinish_ge1 : ∀ (S : NormOrthTuple M 4),
      S.lvl 0 = 0 → S.lvl 1 = 1 → S.lvl 2 = 1 → 1 ≤ S.lvl 3 → HasBaseTriple012 M := by
    intro S hs0 hs1 hs2 hs3
    have hs3_lt := S.lvl_lt 3
    have hc : S.lvl 3 = 1 ∨ S.lvl 3 = 2 ∨ S.lvl 3 = 3 := by omega
    rcases hc with h1 | h2 | h3
    · let f : Fin 4 → Fin 4 := ![1, 2, 3, 0]
      have hf : Function.Injective f :=
        fin4_inj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨C, hC0, hC1, hC2⟩ :=
        contract_equal_triple (k := 1) (l := 1) (by decide) (S.reindex f hf) hs1 hs2 h1
      have hC2' : C.lvl 2 = 0 := (hC2 0).trans hs0
      exact finish_of_three_distinct C (by omega) (by omega) (by omega)
    · let f : Fin 3 → Fin 4 := ![0, 1, 3]
      have hf : Function.Injective f := fin3_inj (by decide) (by decide) (by decide)
      exact finish_of_three_distinct (S.reindex f hf)
        (by change S.lvl 0 ≠ S.lvl 1; omega)
        (by change S.lvl 0 ≠ S.lvl 3; omega)
        (by change S.lvl 1 ≠ S.lvl 3; omega)
    · let f : Fin 3 → Fin 4 := ![0, 1, 3]
      have hf : Function.Injective f := fin3_inj (by decide) (by decide) (by decide)
      exact finish_of_three_distinct (S.reindex f hf)
        (by change S.lvl 0 ≠ S.lvl 1; omega)
        (by change S.lvl 0 ≠ S.lvl 3; omega)
        (by change S.lvl 1 ≠ S.lvl 3; omega)
  rcases hl3_cases with h4_3 | h1 | h2 | h3
  · -- Level pattern `(0, 1, 1, 0)`: adjoin 5th vector `v` via `exists_skew_ext_of_vectors` (`s = 4, r₃ = 3`)!
    obtain ⟨v_raw, hv0, hvC_raw, hvQ_raw, hvL_raw⟩ :=
      exists_skew_ext_of_vectors hn (s := 4) (r₃ := 3) (by decide) (le_refl 3) (by decide) M T₄.vec
    obtain ⟨q, l₄, u₄, hl₄, hu₄, hsq_ne, hfv'⟩ :=
      quartic_level_normalize M (hNoZero v_raw hv0)
    let sq : ℚ_[2] := (2 : ℚ_[2]) ^ (-q)
    let e₄ := sq • v_raw
    have hvC : ∀ i : Fin 3, cubicEval (quarticCubic M (T₄.vec ⟨i.1, by omega⟩)) e₄ = 0 := by
      intro i; change cubicEval _ (sq • v_raw) = 0; rw [cubicEval_smul, hvC_raw i, mul_zero]
    have hvQ : ∀ i j : Fin 4, i.1 ≤ j.1 → quarticQuadSym M (T₄.vec i) (T₄.vec j) e₄ = 0 := by
      intro i j hij; change quarticQuadSym _ _ _ (sq • v_raw) = 0
      rw [(quarticQuadSym M _ _).map_smul_sq, hvQ_raw i j hij, mul_zero]
    have hvL : ∀ i j l : Fin 4, i.1 ≤ j.1 → j.1 ≤ l.1 →
        quarticLinSym M (T₄.vec i) (T₄.vec j) (T₄.vec l) e₄ = 0 := by
      intro i j l hij hjl; change quarticLinSym _ _ _ _ (sq • v_raw) = 0
      rw [map_smul, smul_eq_mul, hvL_raw i j l hij hjl, mul_zero]
    have he₄_nz : quarticEval M e₄ ≠ 0 := hNoZero e₄ (smul_ne_zero hsq_ne hv0)
    by_cases hl₄_pos : 1 ≤ l₄
    · -- `e₄` itself has level `l₄ ∈ {1, 2, 3}`! Replace slot 3 with `0 • T₄.vec 3 + 1 • e₄`!
      obtain ⟨S, hS_init, _, hS3, _⟩ := normOrth4_replace_last T₄ hvC hvQ hvL 0 1 hl₄ hu₄
        (by rw [zero_smul, zero_add, one_smul]; exact hfv')
      exact hfinish_ge1 S ((hS_init 0).2.1.trans h4_0) ((hS_init 1).2.1.trans h4_1)
        ((hS_init 2).2.1.trans h4_2) (by omega)
    · -- `l₄ = 0`: Two-Level-0 Lemma on `(T₄.vec 0, T₄.vec 3, e₄)`!
      have hl₄0 : l₄ = 0 := by omega
      subst hl₄0
      let u₀ := T₄.unit 0
      let u₃ := T₄.unit 3
      have hu₀ : ‖u₀‖ = 1 := T₄.unit_norm 0
      have hu₃ : ‖u₃‖ = 1 := T₄.unit_norm 3
      have hev₀ : quarticEval M (T₄.vec 0) = (u₀ : ℚ_[2]) := by
        have h := T₄.eval_eq 0; rw [h4_0] at h; simpa [u₀] using h
      have hev₃ : quarticEval M (T₄.vec 3) = (u₃ : ℚ_[2]) := by
        have h := T₄.eval_eq 3; rw [h4_3] at h; simpa [u₃] using h
      have hev₄ : quarticEval M e₄ = (u₄ : ℚ_[2]) := by
        have h : quarticEval M e₄ = (((2 : ℤ_[2]) ^ 0 * u₄ : ℤ_[2]) : ℚ_[2]) := hfv'
        simpa using h
      have hlin34 : quarticLin M (T₄.vec 3) (T₄.vec 3) (T₄.vec 3) e₄ = 0 := by
        have h := hvL 3 3 3 (le_refl _) (le_refl _)
        rw [quarticLinSym_self] at h
        exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      have hquad34 : quarticQuad M (T₄.vec 3) (T₄.vec 3) e₄ = 0 := by
        have h := hvQ 3 3 (le_refl _)
        rw [quarticQuadSym_self] at h
        exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      obtain ⟨cz, hcz_eq, _⟩ := pairwise_cubic_val_dvd M hNoZero (l₁ := 0) (l₂ := 0)
        (by decide) (by decide) hu₃ hu₄ (by rw [hev₃]; simp) (by rw [hev₄]; simp) hlin34 hquad34
      rcases dyadic_int_even_or_odd cz with ⟨d, hcz_even⟩ | ⟨k_c, hcz_odd⟩
      · -- `cz = 2 * d` is EVEN: check `T₄.vec 3 + (±1) • e₄`!
        obtain ⟨k₃, hk₃⟩ := (dyadic_unit_iff_odd u₃).mp hu₃
        obtain ⟨k₄, hk₄⟩ := (dyadic_unit_iff_odd u₄).mp hu₄
        let s : ℤ_[2] := k₃ + k₄ + 1
        have hu34 : u₃ + u₄ = 2 * s := by dsimp [s]; rw [hk₃, hk₄]; ring
        -- Helper: if `ε : ℤ_[2]` (`ε ∈ {1, -1}`) makes `u₃ + ε^3 * cz + u₄ = 2^m * u_g`
        -- with `m ∈ {1, 2, 3}` (or `4 * k + l_g` with `1 ≤ l_g ≤ 3`), we finish via `hfinish_ge1`!
        have hfrom_eps : ∀ (ε : ℤ_[2]), (ε = 1 ∨ ε = -1) →
            ∀ (k_sc l_g : ℕ) (u_g : ℤ_[2]), 1 ≤ l_g → l_g < 4 → ‖u_g‖ = 1 →
            u₃ + ε ^ 3 * cz + u₄ = (2 : ℤ_[2]) ^ (4 * k_sc + l_g) * u_g →
            HasBaseTriple012 M := by
          intro ε hε k_sc l_g u_g hlg1 hlg4 hu_g hval_z
          let sc : ℚ_[2] := (2 : ℚ_[2]) ^ (-(k_sc : ℤ))
          have hε4 : ε ^ 4 = 1 := by rcases hε with rfl | rfl <;> norm_num
          have hcomb_ev : quarticEval M (sc • T₄.vec 3 + (sc * (ε : ℚ_[2])) • e₄) =
              (((2 : ℤ_[2]) ^ l_g * u_g : ℤ_[2]) : ℚ_[2]) := by
            have h0ev := (eval_and_ne_zero_skew_triple hNoZero T₄ he₄_nz hvC hvQ hvL 0 0
              sc (sc * (ε : ℚ_[2])) (Or.inl (zpow_ne_zero _ (by norm_num)))).2
            simp only [zero_smul, zero_add, zero_pow (by decide : 4 ≠ 0), zero_mul] at h0ev
            rw [h0ev, hev₃, hev₄, hcz_eq]
            have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
            have hsc4 : sc ^ 4 * (2 : ℚ_[2]) ^ (4 * k_sc) = 1 := by
              dsimp [sc]
              have hp : ((2 : ℚ_[2]) ^ (-(k_sc : ℤ))) ^ 4 = (2 : ℚ_[2]) ^ (-(4 * (k_sc : ℤ))) := by
                rw [← zpow_natCast ((2 : ℚ_[2]) ^ (-(k_sc : ℤ))) 4, ← zpow_mul]
                congr 1; push_cast; ring
              rw [hp, ← zpow_natCast (2 : ℚ_[2]) (4 * k_sc), ← zpow_add₀ h2_ne]
              have : -(4 * (k_sc : ℤ)) + ((4 * k_sc : ℕ) : ℤ) = 0 := by push_cast; ring
              rw [this, zpow_zero]
            have hval_q : (u₃ : ℚ_[2]) + (ε : ℚ_[2]) ^ 3 * (cz : ℚ_[2]) +
                (ε : ℚ_[2]) ^ 4 * (u₄ : ℚ_[2]) =
                (2 : ℚ_[2]) ^ (4 * k_sc) * (((2 : ℤ_[2]) ^ l_g * u_g : ℤ_[2]) : ℚ_[2]) := by
              have hz' : u₃ + ε ^ 3 * cz + ε ^ 4 * u₄ =
                  (2 : ℤ_[2]) ^ (4 * k_sc) * ((2 : ℤ_[2]) ^ l_g * u_g) := by
                rw [hε4, one_mul, hval_z, pow_add, mul_assoc]
              have hq' := congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) hz'
              push_cast at hq' ⊢
              have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
              rw [h2coe] at hq' ⊢
              linear_combination hq'
            calc sc ^ 4 * (u₃ : ℚ_[2]) + sc * (sc * (ε : ℚ_[2])) ^ 3 * (cz : ℚ_[2]) +
                  (sc * (ε : ℚ_[2])) ^ 4 * (u₄ : ℚ_[2])
                = sc ^ 4 * ((u₃ : ℚ_[2]) + (ε : ℚ_[2]) ^ 3 * (cz : ℚ_[2]) +
                    (ε : ℚ_[2]) ^ 4 * (u₄ : ℚ_[2])) := by ring
              _ = (sc ^ 4 * (2 : ℚ_[2]) ^ (4 * k_sc)) *
                    (((2 : ℤ_[2]) ^ l_g * u_g : ℤ_[2]) : ℚ_[2]) := by rw [hval_q]; ring
              _ = (((2 : ℤ_[2]) ^ l_g * u_g : ℤ_[2]) : ℚ_[2]) := by rw [hsc4, one_mul]
          obtain ⟨S, hS_init, _, hS3, _⟩ := normOrth4_replace_last T₄ hvC hvQ hvL
            sc (sc * (ε : ℚ_[2])) hlg4 hu_g hcomb_ev
          exact hfinish_ge1 S ((hS_init 0).2.1.trans h4_0) ((hS_init 1).2.1.trans h4_1)
            ((hS_init 2).2.1.trans h4_2) (by omega)
        -- Now cascade `s + d` mod 8 (`F(T₄ 3 + e₄) = 2 * (s + d)`):
        rcases dyadic_int_even_or_odd (s + d) with ⟨m, hsd_ev⟩ | ⟨r₀, hsd_odd⟩
        · rcases dyadic_int_even_or_odd m with ⟨m₁, hm_ev⟩ | ⟨r₁, hm_odd⟩
          · rcases dyadic_int_even_or_odd m₁ with ⟨m₂, hm₁_ev⟩ | ⟨r₂, hm₁_odd⟩
            · -- `u₃ + cz + u₄ = 16 * m₂`! Check `d` parity (`cz = 2 * d`):
              have hplus16 : u₃ + cz + u₄ = 16 * m₂ := by
                calc u₃ + cz + u₄ = (u₃ + u₄) + cz := by ring
                  _ = 2 * (s + d) := by rw [hu34, hcz_even]; ring
                  _ = 16 * m₂ := by rw [hsd_ev, hm_ev, hm₁_ev]; ring
              rcases dyadic_int_even_or_odd d with ⟨d₁, hd_ev⟩ | ⟨rd, hd_odd⟩
              · rcases dyadic_int_even_or_odd d₁ with ⟨d₂, hd₁_ev⟩ | ⟨rd₁, hd₁_odd⟩
                · -- `cz = 8 * d₂` and `u₃ + cz + u₄ = 16 * m₂`: Dumke Hensel on `X • T₄ 3 + e₄` at `X = 1`!
                  exfalso
                  have hcz8 : cz = 8 * d₂ := by rw [hcz_even, hd_ev, hd₁_ev]; ring
                  obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₃ 0 0 cz u₄ 1 (by
                    right
                    have hval_eq : u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + u₄ = 16 * m₂ := by
                      linear_combination hplus16
                    have hder_eq : 4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + cz =
                        (2 : ℤ_[2]) ^ 2 * (1 + 2 * (k₃ + d₂)) := by
                      rw [hcz8, hk₃]; ring
                    have hu_der : ‖(1 + 2 * (k₃ + d₂) : ℤ_[2])‖ = 1 :=
                      (dyadic_unit_iff_odd _).mpr ⟨k₃ + d₂, rfl⟩
                    have hder_norm : ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + cz‖ =
                        (1 / 4 : ℝ) := by
                      rw [hder_eq, norm_mul, norm_pow, dyadic_norm_two_int, hu_der]; norm_num
                    have hval_norm : ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + u₄‖ ≤
                        (1 / 16 : ℝ) := by
                      rw [hval_eq]
                      have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (16 * m₂) := ⟨m₂, by ring⟩
                      have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
                      rw [← hp]
                      exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd
                    refine ⟨by rw [hder_norm]; linarith, by rw [hder_norm]; norm_num,
                      by rw [hder_norm]; norm_num, ⟨3 * u₃, by ring⟩⟩)
                  have ⟨hnz_w, hev_w⟩ := eval_and_ne_zero_skew_triple hNoZero T₄ he₄_nz hvC hvQ hvL
                    0 0 (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
                  simp only [zero_smul, zero_add, zero_pow (by decide : 4 ≠ 0), zero_mul] at hnz_w hev_w
                  have h0_ev : quarticEval M ((z : ℚ_[2]) • T₄.vec 3 + (1 : ℚ_[2]) • e₄) = 0 := by
                    rw [hev_w, hev₃, hev₄, hcz_eq]
                    have hzz : (((u₃ * z ^ 4 + cz * z + u₄ : ℤ_[2]) : ℚ_[2])) = 0 := by
                      have : u₃ * z ^ 4 + cz * z + u₄ = 0 := by linear_combination hz
                      rw [this, PadicInt.coe_zero]
                    push_cast at hzz
                    linear_combination hzz
                  exact hNoZero _ hnz_w h0_ev
                · -- `d₁ = 1 + 2 * rd₁` (`cz = 4 * d₁`): `ε = -1` gives level `3`!
                  apply hfrom_eps (-1) (Or.inr rfl) 0 3 (1 + 2 * (m₂ - rd₁ - 1))
                    (by decide) (by decide) ((dyadic_unit_iff_odd _).mpr ⟨m₂ - rd₁ - 1, rfl⟩)
                  calc u₃ + (-1) ^ 3 * cz + u₄ = (u₃ + cz + u₄) - 2 * cz := by ring
                    _ = 16 * m₂ - 8 * (1 + 2 * rd₁) := by rw [hplus16, hcz_even, hd_ev, hd₁_odd]; ring
                    _ = (2 : ℤ_[2]) ^ (4 * 0 + 3) * (1 + 2 * (m₂ - rd₁ - 1)) := by ring
              · -- `d = 1 + 2 * rd` (`cz = 2 * d`): `ε = -1` gives level `2`!
                apply hfrom_eps (-1) (Or.inr rfl) 0 2 (1 + 2 * (2 * m₂ - rd - 1))
                  (by decide) (by decide) ((dyadic_unit_iff_odd _).mpr ⟨2 * m₂ - rd - 1, rfl⟩)
                calc u₃ + (-1) ^ 3 * cz + u₄ = (u₃ + cz + u₄) - 2 * cz := by ring
                  _ = 16 * m₂ - 4 * (1 + 2 * rd) := by rw [hplus16, hcz_even, hd_odd]; ring
                  _ = (2 : ℤ_[2]) ^ (4 * 0 + 2) * (1 + 2 * (2 * m₂ - rd - 1)) := by ring
            · -- `m₁` odd: `ε = 1` gives level `3`!
              apply hfrom_eps 1 (Or.inl rfl) 0 3 (1 + 2 * r₂) (by decide) (by decide)
                ((dyadic_unit_iff_odd _).mpr ⟨r₂, rfl⟩)
              calc u₃ + 1 ^ 3 * cz + u₄ = (u₃ + u₄) + cz := by ring
                _ = 2 * (s + d) := by rw [hu34, hcz_even]; ring
                _ = (2 : ℤ_[2]) ^ (4 * 0 + 3) * (1 + 2 * r₂) := by
                    rw [hsd_ev, hm_ev, hm₁_odd]; ring
          · -- `m` odd: `ε = 1` gives level `2`!
            apply hfrom_eps 1 (Or.inl rfl) 0 2 (1 + 2 * r₁) (by decide) (by decide)
              ((dyadic_unit_iff_odd _).mpr ⟨r₁, rfl⟩)
            calc u₃ + 1 ^ 3 * cz + u₄ = (u₃ + u₄) + cz := by ring
              _ = 2 * (s + d) := by rw [hu34, hcz_even]; ring
              _ = (2 : ℤ_[2]) ^ (4 * 0 + 2) * (1 + 2 * r₁) := by rw [hsd_ev, hm_odd]; ring
        · -- `s + d` odd: `ε = 1` gives level `1`!
          apply hfrom_eps 1 (Or.inl rfl) 0 1 (1 + 2 * r₀) (by decide) (by decide)
            ((dyadic_unit_iff_odd _).mpr ⟨r₀, rfl⟩)
          calc u₃ + 1 ^ 3 * cz + u₄ = (u₃ + u₄) + cz := by ring
            _ = 2 * (s + d) := by rw [hu34, hcz_even]; ring
            _ = (2 : ℤ_[2]) ^ (4 * 0 + 1) * (1 + 2 * r₀) := by rw [hsd_odd]; ring
      · -- `cz = 1 + 2 * k_c` is ODD: classical Hensel on `1 • T₄.vec 0 + X • T₄.vec 3 + 1 • e₄` at `X = 1`!
        exfalso
        obtain ⟨k₀, hk₀⟩ := (dyadic_unit_iff_odd u₀).mp hu₀
        obtain ⟨k₃, hk₃⟩ := (dyadic_unit_iff_odd u₃).mp hu₃
        obtain ⟨k₄, hk₄⟩ := (dyadic_unit_iff_odd u₄).mp hu₄
        obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₃ 0 0 cz (u₀ + u₄) 1 (by
          left
          have hval_ev : (2 : ℤ_[2]) ^ 1 ∣
              (u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + (u₀ + u₄)) :=
            ⟨k₃ + k_c + k₀ + k₄ + 2, by rw [hk₃, hcz_odd, hk₀, hk₄]; ring⟩
          have hval_le : ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + (u₀ + u₄)‖ ≤
              (1 / 2 : ℝ) := by
            simpa using (padicInt_two_pow_dvd_iff_norm_le 1 _).mp hval_ev
          have hder_unit : ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + cz‖ = 1 :=
            (dyadic_unit_iff_odd _).mpr ⟨2 * u₃ + k_c, by rw [hcz_odd]; ring⟩
          calc ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + (u₀ + u₄)‖
              ≤ 1 / 2 := hval_le
            _ < ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + cz‖ ^ 2 := by
                rw [hder_unit]; norm_num)
        have ⟨hnz_w, hev_w⟩ := eval_and_ne_zero_skew_triple hNoZero T₄ he₄_nz hvC hvQ hvL
          0 1 (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
        have h0_ev : quarticEval M
            ((1 : ℚ_[2]) • T₄.vec ⟨(0 : Fin 3).1, by omega⟩ + (z : ℚ_[2]) • T₄.vec 3 +
              (1 : ℚ_[2]) • e₄) = 0 := by
          have hev₀' : quarticEval M (T₄.vec ⟨(0 : Fin 3).1, by omega⟩) = (u₀ : ℚ_[2]) := hev₀
          rw [hev_w, hev₀', hev₃, hev₄, hcz_eq]
          have hzz : (((u₃ * z ^ 4 + cz * z + (u₀ + u₄) : ℤ_[2]) : ℚ_[2])) = 0 := by
            have : u₃ * z ^ 4 + cz * z + (u₀ + u₄) = 0 := by linear_combination hz
            rw [this, PadicInt.coe_zero]
          push_cast at hzz
          linear_combination hzz
        exact hNoZero _ hnz_w h0_ev
  · exact hfinish_ge1 T₄ h4_0 h4_1 h4_2 (by omega)
  · exact hfinish_ge1 T₄ h4_0 h4_1 h4_2 (by omega)
  · exact hfinish_ge1 T₄ h4_0 h4_1 h4_2 (by omega)

/-- Resolving `NormOrthTuple M 4` of levels `(0, 0, 2, 2)` to `HasBaseTriple012 M`. -/
lemma resolve_0022 {n : ℕ} (hn : 2653 < n)
    {M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2])}
    (hNoZero : ∀ x : Fin n → ℚ_[2], x ≠ 0 → quarticEval M x ≠ 0)
    (T₄ : NormOrthTuple M 4)
    (h0 : T₄.lvl 0 = 0) (h1 : T₄.lvl 1 = 0) (h2 : T₄.lvl 2 = 2) (h3 : T₄.lvl 3 = 2) :
    HasBaseTriple012 M := by
  -- Helper finishing any `NormOrthTuple M 3` of levels `(0, 0, 3)` by shifting `M` by `2^1` to `(1, 1, 0)`!
  have hfrom_003 : ∀ S₃ : NormOrthTuple M 3,
      S₃.lvl 0 = 0 → S₃.lvl 1 = 0 → S₃.lvl 2 = 3 → HasBaseTriple012 M := by
    intro S₃ hs0 hs1 hs2
    apply hasBaseTriple012_of_shift (s := 1) (by decide)
    let S' := S₃.shiftForm 1 (by decide)
    let f : Fin 3 → Fin 3 := ![2, 0, 1]
    have hf : Function.Injective f := fin3_inj (by decide) (by decide) (by decide)
    exact resolve_011 hn (hNoZero_smul_pow hNoZero 1) (S'.reindex f hf)
      (by change (S₃.lvl 2 + 1) % 4 = 0; rw [hs2])
      (by change (S₃.lvl 0 + 1) % 4 = 1; rw [hs0])
      (by change (S₃.lvl 1 + 1) % 4 = 1; rw [hs1])
  obtain ⟨v_raw, hv0, hvC_raw, hvQ_raw, hvL_raw⟩ :=
    exists_skew_ext_of_vectors hn (s := 4) (r₃ := 3) (by decide) (le_refl 3) (by decide) M T₄.vec
  obtain ⟨q, l₄, u₄, hl₄, hu₄, hsq_ne, hfv'⟩ :=
    quartic_level_normalize M (hNoZero v_raw hv0)
  let sq : ℚ_[2] := (2 : ℚ_[2]) ^ (-q)
  let e₄ := sq • v_raw
  have hvC : ∀ i : Fin 3, cubicEval (quarticCubic M (T₄.vec ⟨i.1, by omega⟩)) e₄ = 0 := by
    intro i; change cubicEval _ (sq • v_raw) = 0; rw [cubicEval_smul, hvC_raw i, mul_zero]
  have hvQ : ∀ i j : Fin 4, i.1 ≤ j.1 → quarticQuadSym M (T₄.vec i) (T₄.vec j) e₄ = 0 := by
    intro i j hij; change quarticQuadSym _ _ _ (sq • v_raw) = 0
    rw [(quarticQuadSym M _ _).map_smul_sq, hvQ_raw i j hij, mul_zero]
  have hvL : ∀ i j l : Fin 4, i.1 ≤ j.1 → j.1 ≤ l.1 →
      quarticLinSym M (T₄.vec i) (T₄.vec j) (T₄.vec l) e₄ = 0 := by
    intro i j l hij hjl; change quarticLinSym _ _ _ _ (sq • v_raw) = 0
    rw [map_smul, smul_eq_mul, hvL_raw i j l hij hjl, mul_zero]
  have he₄_nz : quarticEval M e₄ ≠ 0 := hNoZero e₄ (smul_ne_zero hsq_ne hv0)
  obtain ⟨S₄, hS_init, _, hS3, hSu3⟩ := normOrth4_replace_last T₄ hvC hvQ hvL 0 1 hl₄ hu₄
    (by rw [zero_smul, zero_add, one_smul]; exact hfv')
  have hS0 : S₄.lvl 0 = 0 := (hS_init 0).2.1.trans h0
  have hS1 : S₄.lvl 1 = 0 := (hS_init 1).2.1.trans h1
  have hS2 : S₄.lvl 2 = 2 := (hS_init 2).2.1.trans h2
  have hl₄_cases : l₄ = 0 ∨ l₄ = 1 ∨ l₄ = 2 ∨ l₄ = 3 := by omega
  rcases hl₄_cases with rfl | rfl | rfl | rfl
  · -- `l₄ = 0`: `S₄` has levels `(0, 0, 2, 0)` -> contract `{0, 1, 3}` to `(1, 0, 2)`!
    let f : Fin 4 → Fin 4 := ![0, 1, 3, 2]
    have hf : Function.Injective f :=
      fin4_inj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain ⟨C, hC0, hC1, hC2⟩ :=
      contract_equal_triple (k := 1) (l := 0) (by decide) (S₄.reindex f hf) hS0 hS1 hS3
    have hC2' : C.lvl 2 = 2 := (hC2 0).trans hS2
    exact finish_of_three_distinct C (by omega) (by omega) (by omega)
  · -- `l₄ = 1`: `(0, 2, 1)` are 3 distinct levels!
    let f : Fin 3 → Fin 4 := ![0, 2, 3]
    have hf : Function.Injective f := fin3_inj (by decide) (by decide) (by decide)
    exact finish_of_three_distinct (S₄.reindex f hf)
      (by change S₄.lvl 0 ≠ S₄.lvl 2; omega)
      (by change S₄.lvl 0 ≠ S₄.lvl 3; omega)
      (by change S₄.lvl 2 ≠ S₄.lvl 3; omega)
  · -- `l₄ = 2`: Three-Level-2 Lemma on `(T₄.vec 2, T₄.vec 3, e₄)`!
    let u₂ := T₄.unit 2
    let u₃ := T₄.unit 3
    have hu₂ : ‖u₂‖ = 1 := T₄.unit_norm 2
    have hu₃ : ‖u₃‖ = 1 := T₄.unit_norm 3
    -- First check if `u₂ + u₃ = 2 * u_sum` (contract `T₄.vec 2 + T₄.vec 3`) or `u₂ + u₄ = 2 * u_sum`
    -- (contract `S₄.vec 2 + S₄.vec 3`)!
    have htry_orth_pair : ∀ (R : NormOrthTuple M 4),
        R.lvl 0 = 0 → R.lvl 1 = 0 → R.lvl 2 = 2 → R.lvl 3 = 2 →
        (∃ u_sum : ℤ_[2], ‖u_sum‖ = 1 ∧ R.unit 2 + R.unit 3 = 2 * u_sum) →
        HasBaseTriple012 M := by
      intro R hr0 hr1 hr2 hr3 ⟨u_sum, hu_sum, hsum⟩
      let f : Fin 4 → Fin 4 := ![2, 3, 0, 1]
      have hf : Function.Injective f :=
        fin4_inj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      let Rf := R.reindex f hf
      have horth_c := Rf.orth.contract01 (1 : ℚ_[2])
      have hev_c : quarticEval M (Rf.vec 0 + (1 : ℚ_[2]) • Rf.vec 1) =
          (((2 : ℤ_[2]) ^ 3 * u_sum : ℤ_[2]) : ℚ_[2]) := by
        have hlin01 : quarticLin M (Rf.vec 0) (Rf.vec 0) (Rf.vec 0) (Rf.vec 1) = 0 := by
          have h := Rf.orth.lin 0 0 0 1 (le_refl _) (le_refl _) (by decide : (0 : ℕ) < 1)
          rw [quarticLinSym_self] at h
          exact (mul_eq_zero.mp h).resolve_left (by norm_num)
        have hquad01 : quarticQuad M (Rf.vec 0) (Rf.vec 0) (Rf.vec 1) = 0 := by
          have h := Rf.orth.quad 0 0 1 (le_refl _) (by decide : (0 : ℕ) < 1)
          rw [quarticQuadSym_self] at h
          exact (mul_eq_zero.mp h).resolve_left (by norm_num)
        have hcub01 : cubicEval (quarticCubic M (Rf.vec 0)) (Rf.vec 1) = 0 :=
          Rf.orth.cub 0 1 (by decide : (0 : ℕ) < 1)
        have h1s : Rf.vec 0 + (1 : ℚ_[2]) • Rf.vec 1 =
            (1 : ℚ_[2]) • Rf.vec 0 + (1 : ℚ_[2]) • Rf.vec 1 := by simp
        have he0 : quarticEval M (Rf.vec 0) = (((2 : ℤ_[2]) ^ 2 * R.unit 2 : ℤ_[2]) : ℚ_[2]) := by
          have h := R.eval_eq 2; rw [hr2] at h; exact h
        have he1 : quarticEval M (Rf.vec 1) = (((2 : ℤ_[2]) ^ 2 * R.unit 3 : ℤ_[2]) : ℚ_[2]) := by
          have h := R.eval_eq 3; rw [hr3] at h; exact h
        rw [h1s, quarticEval_orth_pair M hlin01 hquad01 hcub01 1 1, one_pow, one_mul, one_mul,
          he0, he1, ← PadicInt.coe_add]
        congr 1
        calc (2 : ℤ_[2]) ^ 2 * R.unit 2 + (2 : ℤ_[2]) ^ 2 * R.unit 3
            = (2 : ℤ_[2]) ^ 2 * (R.unit 2 + R.unit 3) := by ring
          _ = (2 : ℤ_[2]) ^ 3 * u_sum := by rw [hsum]; ring
      let C₃ : NormOrthTuple M 3 :=
        { vec := Fin.cons (Rf.vec 0 + (1 : ℚ_[2]) • Rf.vec 1) (fun t : Fin 2 => Rf.vec t.succ.succ)
          lvl := ![3, 0, 0]
          unit := Fin.cons u_sum (fun t : Fin 2 => Rf.unit t.succ.succ)
          lvl_lt := fun i => by fin_cases i <;> decide
          unit_norm := Fin.cases hu_sum (fun t => Rf.unit_norm t.succ.succ)
          eval_eq := fun i => by
            fin_cases i
            · exact hev_c
            · change quarticEval M (R.vec 0) = (((2 : ℤ_[2]) ^ 0 * R.unit 0 : ℤ_[2]) : ℚ_[2])
              have h := R.eval_eq 0; rwa [hr0] at h
            · change quarticEval M (R.vec 1) = (((2 : ℤ_[2]) ^ 0 * R.unit 1 : ℤ_[2]) : ℚ_[2])
              have h := R.eval_eq 1; rwa [hr1] at h
          orth := horth_c }
      let g : Fin 3 → Fin 3 := ![1, 2, 0]
      have hg : Function.Injective g := fin3_inj (by decide) (by decide) (by decide)
      exact hfrom_003 (C₃.reindex g hg) rfl rfl rfl
    have hm2 := dyadic_unit_mod4_cases u₂ hu₂
    have hm3 := dyadic_unit_mod4_cases u₃ hu₃
    have hm4 := dyadic_unit_mod4_cases u₄ hu₄
    have hS_u2 : S₄.unit 2 = u₂ := (hS_init 2).2.2
    -- Check mod-4 classes of `(u₂, u₃, u₄)`: if `u₂ ≡ u₃` or `u₂ ≡ u₄`, `htry_orth_pair` finishes;
    -- otherwise `u₃ ≡ u₄ (mod 4)`, so `u₃ + u₄ = 2 * u_sum` with `‖u_sum‖ = 1`!
    have h34_or_done : HasBaseTriple012 M ∨ (∃ u_sum : ℤ_[2], ‖u_sum‖ = 1 ∧ u₃ + u₄ = 2 * u_sum) := by
      rcases hm2 with ⟨k2, hk2⟩ | ⟨k2, hk2⟩ <;>
        rcases hm3 with ⟨k3, hk3⟩ | ⟨k3, hk3⟩
      · left; exact htry_orth_pair T₄ h0 h1 h2 h3
          ⟨1 + 2 * (k2 + k3), (dyadic_unit_iff_odd _).mpr ⟨k2 + k3, rfl⟩,
            by change u₂ + u₃ = _; rw [hk2, hk3]; ring⟩
      · rcases hm4 with ⟨k4, hk4⟩ | ⟨k4, hk4⟩
        · left; exact htry_orth_pair S₄ hS0 hS1 hS2 hS3
            ⟨1 + 2 * (k2 + k4), (dyadic_unit_iff_odd _).mpr ⟨k2 + k4, rfl⟩,
              by rw [hS_u2, hSu3, hk2, hk4]; ring⟩
        · right; exact ⟨1 + 2 * (k3 + k4 + 1), (dyadic_unit_iff_odd _).mpr ⟨k3 + k4 + 1, rfl⟩,
            by rw [hk3, hk4]; ring⟩
      · rcases hm4 with ⟨k4, hk4⟩ | ⟨k4, hk4⟩
        · right; exact ⟨1 + 2 * (k3 + k4), (dyadic_unit_iff_odd _).mpr ⟨k3 + k4, rfl⟩,
            by rw [hk3, hk4]; ring⟩
        · left; exact htry_orth_pair S₄ hS0 hS1 hS2 hS3
            ⟨1 + 2 * (k2 + k4 + 1), (dyadic_unit_iff_odd _).mpr ⟨k2 + k4 + 1, rfl⟩,
              by rw [hS_u2, hSu3, hk2, hk4]; ring⟩
      · left; exact htry_orth_pair T₄ h0 h1 h2 h3
          ⟨1 + 2 * (k2 + k3 + 1), (dyadic_unit_iff_odd _).mpr ⟨k2 + k3 + 1, rfl⟩,
            by change u₂ + u₃ = _; rw [hk2, hk3]; ring⟩
    rcases h34_or_done with hdone | ⟨u_sum, hu_sum, h34_sum⟩
    · exact hdone
    · -- `u₃ + u₄ = 2 * u_sum` with `‖u_sum‖ = 1`! Analyze `cz = C(T₄.vec 3)(e₄)`:
      have hev₂ : quarticEval M (T₄.vec 2) = (((2 : ℤ_[2]) ^ 2 * u₂ : ℤ_[2]) : ℚ_[2]) := by
        have h := T₄.eval_eq 2; rwa [h2] at h
      have hev₃ : quarticEval M (T₄.vec 3) = (((2 : ℤ_[2]) ^ 2 * u₃ : ℤ_[2]) : ℚ_[2]) := by
        have h := T₄.eval_eq 3; rwa [h3] at h
      have hev₄ : quarticEval M e₄ = (((2 : ℤ_[2]) ^ 2 * u₄ : ℤ_[2]) : ℚ_[2]) := hfv'
      have hlin34 : quarticLin M (T₄.vec 3) (T₄.vec 3) (T₄.vec 3) e₄ = 0 := by
        have h := hvL 3 3 3 (le_refl _) (le_refl _)
        rw [quarticLinSym_self] at h
        exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      have hquad34 : quarticQuad M (T₄.vec 3) (T₄.vec 3) e₄ = 0 := by
        have h := hvQ 3 3 (le_refl _)
        rw [quarticQuadSym_self] at h
        exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      obtain ⟨cz, hcz_eq, hcz_dvd4⟩ := pairwise_cubic_val_dvd M hNoZero (l₁ := 2) (l₂ := 2)
        (by decide) (by decide) hu₃ hu₄ hev₃ hev₄ hlin34 hquad34
      have hdiv_val : ((2 + 3 * 2 + 1) / 4 : ℕ) = 2 := by decide
      rw [hdiv_val] at hcz_dvd4
      rcases hcz_dvd4 with ⟨d, hcz4⟩
      rcases dyadic_int_even_or_odd d with ⟨d₁, hd_ev⟩ | ⟨kd, hd_odd⟩
      · rcases dyadic_int_even_or_odd d₁ with ⟨d₂, hd₁_ev⟩ | ⟨kd₁, hd₁_odd⟩
        · -- `cz = 16 * d₂`: `T₄.vec 3 + e₄` has exact level `3`!
          obtain ⟨ks, hks⟩ := (dyadic_unit_iff_odd u_sum).mp hu_sum
          let u_new : ℤ_[2] := 1 + 2 * (ks + d₂)
          have hu_new : ‖u_new‖ = 1 := (dyadic_unit_iff_odd _).mpr ⟨ks + d₂, rfl⟩
          have hw_ev : quarticEval M ((1 : ℚ_[2]) • T₄.vec 3 + (1 : ℚ_[2]) • e₄) =
              (((2 : ℤ_[2]) ^ 3 * u_new : ℤ_[2]) : ℚ_[2]) := by
            rw [quarticEval_skew_pair M hlin34 hquad34 1 1, hev₃, hev₄, hcz_eq]
            have hz : (2 : ℤ_[2]) ^ 2 * u₃ + cz + (2 : ℤ_[2]) ^ 2 * u₄ =
                (2 : ℤ_[2]) ^ 3 * u_new := by
              dsimp [u_new]
              have h34' : (2 : ℤ_[2]) ^ 2 * u₃ + (2 : ℤ_[2]) ^ 2 * u₄ = 8 * u_sum := by
                calc (2 : ℤ_[2]) ^ 2 * u₃ + (2 : ℤ_[2]) ^ 2 * u₄ = 4 * (u₃ + u₄) := by ring
                  _ = 8 * u_sum := by rw [h34_sum]; ring
              linear_combination h34' + hcz4 + 4 * hd_ev + 8 * hd₁_ev + 8 * hks
            have hq := congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) hz
            push_cast at hq ⊢
            have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
            rw [h2coe] at hq ⊢
            linear_combination hq
          obtain ⟨R₄, hR_init, _, hR3, _⟩ :=
            normOrth4_replace_last T₄ hvC hvQ hvL 1 1 (by decide) hu_new hw_ev
          let f : Fin 3 → Fin 4 := ![0, 1, 3]
          have hf : Function.Injective f := fin3_inj (by decide) (by decide) (by decide)
          exact hfrom_003 (R₄.reindex f hf) ((hR_init 0).2.1.trans h0)
            ((hR_init 1).2.1.trans h1) hR3
        · -- `d₁ = 1 + 2 * kd₁` (`cz = 8 * d₁`): one of `ε ∈ {1, -1}` gives `4 ∣ (u_sum + ε * d₁)`
          -- and strict classical Hensel on `P(X) = u₃ X^4 + (2 * ε * d₁) X + u₄` at `X = 1`!
          exfalso
          have hd₁_norm : ‖d₁‖ = 1 := (dyadic_unit_iff_odd _).mpr ⟨kd₁, hd₁_odd⟩
          obtain ⟨ks, hks⟩ := (dyadic_unit_iff_odd u_sum).mp hu_sum
          obtain ⟨ε, hε_cases, m_ev, hm_eq⟩ :
              ∃ ε : ℤ_[2], (ε = 1 ∨ ε = -1) ∧ ∃ m_ev : ℤ_[2], u_sum + ε * d₁ = 4 * m_ev := by
            rcases dyadic_int_even_or_odd (ks + kd₁ + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
            · refine ⟨1, Or.inl rfl, r, ?_⟩
              rw [hks, hd₁_odd]
              linear_combination 2 * hr
            · refine ⟨-1, Or.inr rfl, r - kd₁, ?_⟩
              rw [hks, hd₁_odd]
              linear_combination 2 * hr
          have hε3 : ε ^ 3 = ε := by rcases hε_cases with rfl | rfl <;> norm_num
          have hε4 : ε ^ 4 = 1 := by rcases hε_cases with rfl | rfl <;> norm_num
          have hε_unit : ‖ε‖ = 1 := by
            rcases hε_cases with rfl | rfl <;> simp
          obtain ⟨k_ed, hk_ed⟩ := (dyadic_unit_iff_odd (ε * d₁)).mp (by
            rw [norm_mul, hε_unit, hd₁_norm, mul_one])
          obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₃ 0 0 (2 * ε * d₁) u₄ 1 (by
            left
            have hval8 : u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * ε * d₁) * 1 + u₄ = 8 * m_ev := by
              linear_combination h34_sum + 2 * hm_eq
            have hval_le : ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * ε * d₁) * 1 + u₄‖ ≤
                (1 / 8 : ℝ) := by
              rw [hval8]
              have hdvd : (2 : ℤ_[2]) ^ 3 ∣ (8 * m_ev) := ⟨m_ev, by ring⟩
              have hp : ((1 / 2 : ℝ) ^ 3) = (1 / 8 : ℝ) := by norm_num
              rw [← hp]
              exact (padicInt_two_pow_dvd_iff_norm_le 3 _).mp hdvd
            have hder_eq : 4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 2 * ε * d₁ =
                (2 : ℤ_[2]) * (1 + 2 * (u₃ + k_ed)) := by
              have : ε * d₁ = 1 + 2 * k_ed := hk_ed
              linear_combination 2 * this
            have hu_d : ‖(1 + 2 * (u₃ + k_ed) : ℤ_[2])‖ = 1 :=
              (dyadic_unit_iff_odd _).mpr ⟨u₃ + k_ed, rfl⟩
            have hder_norm : ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 2 * ε * d₁‖ =
                (1 / 2 : ℝ) := by
              rw [hder_eq, norm_mul, dyadic_norm_two_int, hu_d]; norm_num
            rw [hder_norm]; nlinarith)
          have ⟨hnz_w, hev_w⟩ := eval_and_ne_zero_skew_triple hNoZero T₄ he₄_nz hvC hvQ hvL
            0 0 (z : ℚ_[2]) (ε : ℚ_[2]) (Or.inr (by
              rcases hε_cases with rfl | rfl <;> norm_num))
          simp only [zero_smul, zero_add, zero_pow (by decide : 4 ≠ 0), zero_mul] at hnz_w hev_w
          have h0_ev : quarticEval M ((z : ℚ_[2]) • T₄.vec 3 + (ε : ℚ_[2]) • e₄) = 0 := by
            rw [hev_w, hev₃, hev₄, hcz_eq]
            have hz4 : (2 : ℤ_[2]) ^ 2 * u₃ * z ^ 4 + z * ε ^ 3 * cz +
                ε ^ 4 * ((2 : ℤ_[2]) ^ 2 * u₄) = 0 := by
              rw [hε3, hε4, hcz4, hd_ev]
              have hzz : u₃ * z ^ 4 + 2 * ε * d₁ * z + u₄ = 0 := by linear_combination hz
              linear_combination 4 * hzz
            have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz4
            rw [PadicInt.coe_zero] at hq
            push_cast at hq ⊢
            have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
            rw [h2coe] at hq ⊢
            linear_combination hq
          exact hNoZero _ hnz_w h0_ev
      · -- `d = 1 + 2 * kd` (`cz = 4 * d`, `d` odd): classical Hensel on `T₄ 2 + X • T₄ 3 + e₄` at `X = 1`!
        exfalso
        obtain ⟨k₂, hk₂⟩ := (dyadic_unit_iff_odd u₂).mp hu₂
        obtain ⟨k₃, hk₃⟩ := (dyadic_unit_iff_odd u₃).mp hu₃
        obtain ⟨k₄, hk₄⟩ := (dyadic_unit_iff_odd u₄).mp hu₄
        obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₃ 0 0 d (u₂ + u₄) 1 (by
          left
          have hval_ev : (2 : ℤ_[2]) ^ 1 ∣
              (u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (u₂ + u₄)) :=
            ⟨k₃ + kd + k₂ + k₄ + 2, by rw [hk₃, hd_odd, hk₂, hk₄]; ring⟩
          have hval_le : ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (u₂ + u₄)‖ ≤
              (1 / 2 : ℝ) := by
            simpa using (padicInt_two_pow_dvd_iff_norm_le 1 _).mp hval_ev
          have hder_unit : ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + d‖ = 1 :=
            (dyadic_unit_iff_odd _).mpr ⟨2 * u₃ + kd, by rw [hd_odd]; ring⟩
          calc ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (u₂ + u₄)‖
              ≤ 1 / 2 := hval_le
            _ < ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + d‖ ^ 2 := by
                rw [hder_unit]; norm_num)
        have ⟨hnz_w, hev_w⟩ := eval_and_ne_zero_skew_triple hNoZero T₄ he₄_nz hvC hvQ hvL
          2 1 (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
        have h0_ev : quarticEval M
            ((1 : ℚ_[2]) • T₄.vec ⟨(2 : Fin 3).1, by omega⟩ + (z : ℚ_[2]) • T₄.vec 3 +
              (1 : ℚ_[2]) • e₄) = 0 := by
          have hev₂' : quarticEval M (T₄.vec ⟨(2 : Fin 3).1, by omega⟩) =
              (((2 : ℤ_[2]) ^ 2 * u₂ : ℤ_[2]) : ℚ_[2]) := hev₂
          rw [hev_w, hev₂', hev₃, hev₄, hcz_eq]
          have hz4 : (2 : ℤ_[2]) ^ 2 * u₂ + (2 : ℤ_[2]) ^ 2 * u₃ * z ^ 4 +
              z * cz + (2 : ℤ_[2]) ^ 2 * u₄ = 0 := by
            rw [hcz4]
            have hzz : u₃ * z ^ 4 + d * z + (u₂ + u₄) = 0 := by linear_combination hz
            linear_combination 4 * hzz
          have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz4
          rw [PadicInt.coe_zero] at hq
          push_cast at hq ⊢
          have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
          rw [h2coe] at hq ⊢
          linear_combination hq
        exact hNoZero _ hnz_w h0_ev
  · -- `l₄ = 3`: `(0, 2, 3)` are 3 distinct levels!
    let f : Fin 3 → Fin 4 := ![0, 2, 3]
    have hf : Function.Injective f := fin3_inj (by decide) (by decide) (by decide)
    exact finish_of_three_distinct (S₄.reindex f hf)
      (by change S₄.lvl 0 ≠ S₄.lvl 2; omega)
      (by change S₄.lvl 0 ≠ S₄.lvl 3; omega)
      (by change S₄.lvl 2 ≠ S₄.lvl 3; omega)

/-- **Stage 1 Main Theorem**:
under `2653 < n` and `hNoZero`, `HasBaseTriple012 M` holds (i.e. some `2^r • M` with `r < 4`
admits a normalized completely orthogonal triple of exact dyadic levels `(0, 1, 2)`). -/
theorem exists_base_triple_012 {n : ℕ} (hn : 2653 < n)
    (M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2]))
    (hNoZero : ∀ x : Fin n → ℚ_[2], x ≠ 0 → quarticEval M x ≠ 0) :
    HasBaseTriple012 M := by
  obtain ⟨T₁, _⟩ := (NormOrthTuple.empty M).extend hn (by decide) hNoZero
  obtain ⟨T₂, _⟩ := T₁.extend hn (by decide) hNoZero
  obtain ⟨T₃, _⟩ := T₂.extend hn (by decide) hNoZero
  obtain ⟨T₄, _⟩ := T₃.extend hn (by decide) hNoZero
  -- Exhaustive classification of the 4-tuple `(T₄.lvl 0, T₄.lvl 1, T₄.lvl 2, T₄.lvl 3)` in `{0..3}^4`:
  -- Case 1: 3 pairwise-distinct indices exist -> `finish_of_three_distinct`!
  by_cases h3dist : ∃ a b c : Fin 4,
      T₄.lvl a ≠ T₄.lvl b ∧ T₄.lvl a ≠ T₄.lvl c ∧ T₄.lvl b ≠ T₄.lvl c
  · rcases h3dist with ⟨a, b, c, hab, hac, hbc⟩
    have hf : Function.Injective ![a, b, c] := fin3_inj
      (fun h => hab (congr_arg T₄.lvl h))
      (fun h => hac (congr_arg T₄.lvl h))
      (fun h => hbc (congr_arg T₄.lvl h))
    exact finish_of_three_distinct (T₄.reindex ![a, b, c] hf) hab hac hbc
  · -- At most 2 distinct values occur among `{T₄.lvl 0, T₄.lvl 1, T₄.lvl 2, T₄.lvl 3}`!
    -- Case 2: 3 indices share the same level `l`!
    by_cases h3eq : ∃ (a b c d : Fin 4),
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        T₄.lvl a = T₄.lvl b ∧ T₄.lvl b = T₄.lvl c
    · rcases h3eq with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hl_ab, hl_bc⟩
      let r : ℕ := (4 - T₄.lvl a) % 4
      have hr : r < 4 := Nat.mod_lt _ (by decide)
      apply hasBaseTriple012_of_shift hr
      let f : Fin 4 → Fin 4 := ![a, b, c, d]
      have hf : Function.Injective f := fin4_inj hab hac had hbc hbd hcd
      let S₄ := (T₄.reindex f hf).shiftForm r hr
      have hla_lt := T₄.lvl_lt a
      have hS0 : S₄.lvl 0 = 0 := by change (T₄.lvl a + r) % 4 = 0; dsimp [r]; omega
      have hS1 : S₄.lvl 1 = 0 := by change (T₄.lvl b + r) % 4 = 0; dsimp [r]; omega
      have hS2 : S₄.lvl 2 = 0 := by change (T₄.lvl c + r) % 4 = 0; dsimp [r]; omega
      obtain ⟨C₃, hC0, hC1, hC2⟩ :=
        contract_equal_triple (k := 1) (l := 0) (by decide) S₄ hS0 hS1 hS2
      have hC2' : C₃.lvl 2 = S₄.lvl 3 := hC2 0
      have hC3_lt := C₃.lvl_lt 2
      have hC2_cases : C₃.lvl 2 = 0 ∨ C₃.lvl 2 = 1 ∨ C₃.lvl 2 = 2 ∨ C₃.lvl 2 = 3 := by omega
      have hNoZero' := hNoZero_smul_pow hNoZero r
      rcases hC2_cases with hd0 | hd1 | hd2 | hd3
      · -- `C₃` has levels `(1, 0, 0)`! Extend once to `C₄` (`(1, 0, 0, l')`):
        obtain ⟨C₄, hC₄⟩ := C₃.extend hn (le_refl 3) hNoZero'
        have hc4_0 : C₄.lvl 0 = 1 := (hC₄ 0).2.1.trans hC0
        have hc4_1 : C₄.lvl 1 = 0 := (hC₄ 1).2.1.trans hC1
        have hc4_2 : C₄.lvl 2 = 0 := (hC₄ 2).2.1.trans hd0
        have hl'_lt := C₄.lvl_lt 3
        have hl'_cases : C₄.lvl 3 = 0 ∨ C₄.lvl 3 = 1 ∨ C₄.lvl 3 = 2 ∨ C₄.lvl 3 = 3 := by omega
        rcases hl'_cases with hl'0 | hl'1 | hl'2 | hl'3
        · -- `(1, 0, 0, 0)` -> contract `{1, 2, 3}` to `(1, 0, 1)` -> `resolve_011`!
          let g4 : Fin 4 → Fin 4 := ![1, 2, 3, 0]
          have hg4 : Function.Injective g4 :=
            fin4_inj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          obtain ⟨D₃, hD0, hD1, hD2⟩ :=
            contract_equal_triple (k := 1) (l := 0) (by decide) (C₄.reindex g4 hg4) hc4_1 hc4_2 hl'0
          have hD2' : D₃.lvl 2 = 1 := (hD2 0).trans hc4_0
          let g3 : Fin 3 → Fin 3 := ![1, 0, 2]
          have hg3 : Function.Injective g3 := fin3_inj (by decide) (by decide) (by decide)
          exact resolve_011 hn hNoZero' (D₃.reindex g3 hg3) hD1 hD0 hD2'
        · -- `(1, 0, 0, 1)` -> pick `![1, 0, 3]` -> `(0, 1, 1)` -> `resolve_011`!
          let g3 : Fin 3 → Fin 4 := ![1, 0, 3]
          have hg3 : Function.Injective g3 := fin3_inj (by decide) (by decide) (by decide)
          exact resolve_011 hn hNoZero' (C₄.reindex g3 hg3) hc4_1 hc4_0 hl'1
        · let g3 : Fin 3 → Fin 4 := ![1, 0, 3]
          have hg3 : Function.Injective g3 := fin3_inj (by decide) (by decide) (by decide)
          exact finish_of_three_distinct (C₄.reindex g3 hg3)
            (by change C₄.lvl 1 ≠ C₄.lvl 0; omega)
            (by change C₄.lvl 1 ≠ C₄.lvl 3; omega)
            (by change C₄.lvl 0 ≠ C₄.lvl 3; omega)
        · let g3 : Fin 3 → Fin 4 := ![1, 0, 3]
          have hg3 : Function.Injective g3 := fin3_inj (by decide) (by decide) (by decide)
          exact finish_of_three_distinct (C₄.reindex g3 hg3)
            (by change C₄.lvl 1 ≠ C₄.lvl 0; omega)
            (by change C₄.lvl 1 ≠ C₄.lvl 3; omega)
            (by change C₄.lvl 0 ≠ C₄.lvl 3; omega)
      · -- `C₃` has levels `(1, 0, 1)` -> reindex `![1, 0, 2]` -> `resolve_011`!
        let g3 : Fin 3 → Fin 3 := ![1, 0, 2]
        have hg3 : Function.Injective g3 := fin3_inj (by decide) (by decide) (by decide)
        exact resolve_011 hn hNoZero' (C₃.reindex g3 hg3) hC1 hC0 hd1
      · exact finish_of_three_distinct C₃ (by omega) (by omega) (by omega)
      · exact finish_of_three_distinct C₃ (by omega) (by omega) (by omega)
    · -- Neither 3 distinct nor 3 equal: the 4 levels MUST form two distinct equal pairs `(2 + 2)`!
      have h22 : ∃ (a b c d : Fin 4),
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          T₄.lvl a = T₄.lvl b ∧ T₄.lvl c = T₄.lvl d ∧ T₄.lvl a ≠ T₄.lvl c := by
        have h0 := T₄.lvl_lt 0; have h1 := T₄.lvl_lt 1
        have h2 := T₄.lvl_lt 2; have h3 := T₄.lvl_lt 3
        -- Check which element pairs up with `0`:
        by_cases he01 : T₄.lvl 0 = T₄.lvl 1
        · refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
            he01, ?_, ?_⟩
          · by_contra hne23
            by_cases he02 : T₄.lvl 0 = T₄.lvl 2
            · exact h3eq ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide,
                by decide, he01, he01.symm.trans he02⟩
            · by_cases he03 : T₄.lvl 0 = T₄.lvl 3
              · exact h3eq ⟨0, 1, 3, 2, by decide, by decide, by decide, by decide, by decide,
                  by decide, he01, he01.symm.trans he03⟩
              · exact h3dist ⟨0, 2, 3, he02, he03, hne23⟩
          · intro he02
            exact h3eq ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide,
              by decide, he01, he01.symm.trans he02⟩
        · by_cases he02 : T₄.lvl 0 = T₄.lvl 2
          · refine ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
              he02, ?_, he01⟩
            by_contra hne13
            by_cases he03 : T₄.lvl 0 = T₄.lvl 3
            · exact h3eq ⟨0, 2, 3, 1, by decide, by decide, by decide, by decide, by decide,
                by decide, he02, he02.symm.trans he03⟩
            · exact h3dist ⟨0, 1, 3, he01, he03, hne13⟩
          · by_cases he03 : T₄.lvl 0 = T₄.lvl 3
            · refine ⟨0, 3, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
                he03, ?_, he01⟩
              by_contra hne12
              exact h3dist ⟨0, 1, 2, he01, he02, hne12⟩
            · exfalso
              by_cases he12 : T₄.lvl 1 = T₄.lvl 2
              · by_cases he13 : T₄.lvl 1 = T₄.lvl 3
                · exact h3eq ⟨1, 2, 3, 0, by decide, by decide, by decide, by decide, by decide,
                    by decide, he12, he12.symm.trans he13⟩
                · exact h3dist ⟨0, 1, 3, he01, he03, he13⟩
              · exact h3dist ⟨0, 1, 2, he01, he02, he12⟩
      rcases h22 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hlab, hlcd, hne_ac⟩
      let f : Fin 4 → Fin 4 := ![a, b, c, d]
      have hf : Function.Injective f := fin4_inj hab hac had hbc hbd hcd
      let P₄ := T₄.reindex f hf
      have hla := T₄.lvl_lt a
      have hlc := T₄.lvl_lt c
      let r : ℕ := (4 - T₄.lvl a) % 4
      have hr : r < 4 := Nat.mod_lt _ (by decide)
      apply hasBaseTriple012_of_shift hr
      let S₄ := P₄.shiftForm r hr
      have hNoZero' := hNoZero_smul_pow hNoZero r
      have hS0 : S₄.lvl 0 = 0 := by change (T₄.lvl a + r) % 4 = 0; dsimp [r]; omega
      have hS1 : S₄.lvl 1 = 0 := by change (T₄.lvl b + r) % 4 = 0; dsimp [r]; omega
      have hS23 : S₄.lvl 2 = S₄.lvl 3 := by
        change (T₄.lvl c + r) % 4 = (T₄.lvl d + r) % 4; rw [hlcd]
      have hS2_ne0 : S₄.lvl 2 ≠ 0 := by
        change (T₄.lvl c + r) % 4 ≠ 0; dsimp [r]; omega
      have hS2_lt := S₄.lvl_lt 2
      have hS2_cases : S₄.lvl 2 = 1 ∨ S₄.lvl 2 = 2 ∨ S₄.lvl 2 = 3 := by omega
      rcases hS2_cases with hs1 | hs2 | hs3
      · -- `(0, 0, 1, 1)` -> pick `![0, 2, 3]` -> `(0, 1, 1)` -> `resolve_011`!
        let g3 : Fin 3 → Fin 4 := ![0, 2, 3]
        have hg3 : Function.Injective g3 := fin3_inj (by decide) (by decide) (by decide)
        exact resolve_011 hn hNoZero' (S₄.reindex g3 hg3) hS0 hs1 (hS23.symm.trans hs1)
      · -- `(0, 0, 2, 2)` -> `resolve_0022`!
        exact resolve_0022 hn hNoZero' S₄ hS0 hS1 hs2 (hS23.symm.trans hs2)
      · -- `(0, 0, 3, 3)` -> shift by `1` to `(1, 1, 0, 0)` -> pick `![2, 0, 1]` -> `resolve_011`!
        apply hasBaseTriple012_of_shift (s := 1) (by decide)
        let U₄ := S₄.shiftForm 1 (by decide)
        let g3 : Fin 3 → Fin 4 := ![2, 0, 1]
        have hg3 : Function.Injective g3 := fin3_inj (by decide) (by decide) (by decide)
        exact resolve_011 hn (hNoZero_smul_pow hNoZero' 1) (U₄.reindex g3 hg3)
          (by change (S₄.lvl 2 + 1) % 4 = 0; rw [hs3])
          (by change (S₄.lvl 0 + 1) % 4 = 1; rw [hS0])
          (by change (S₄.lvl 1 + 1) % 4 = 1; rw [hS1])

end Stage1Reduction

end Stage1BaseTriple

section Stage2ANoLevelThree

/-- Membership in the common zero locus of 3 trilinear cubics `C`, a list `Q` of polarized
quadratic forms, and a list `L` of linear functionals. -/
def InCQLSubspace {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V))
    (L : List (V →ₗ[ℚ_[2]] ℚ_[2])) (v : V) : Prop :=
  (∀ i : Fin 3, cubicEval (C i) v = 0) ∧
  (∀ q ∈ Q, q v = 0) ∧
  (∀ φ ∈ L, φ v = 0)

lemma inCQLSubspace_smul {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {C : Fin 3 → TrilinearForm ℚ_[2] V}
    {Q : List (PolarizedQuadForm ℚ_[2] V)}
    {L : List (V →ₗ[ℚ_[2]] ℚ_[2])} {v : V}
    (hv : InCQLSubspace C Q L v) (s : ℚ_[2]) :
    InCQLSubspace C Q L (s • v) := by
  refine ⟨fun i => ?_, fun q hq => ?_, fun φ hφ => ?_⟩
  · rw [cubicEval_smul, hv.1 i, mul_zero]
  · rw [q.map_smul_sq, hv.2.1 q hq, mul_zero]
  · rw [map_smul, smul_eq_mul, hv.2.2 φ hφ, mul_zero]

lemma inCQLSubspace_mono {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {C : Fin 3 → TrilinearForm ℚ_[2] V}
    {Q₁ Q₂ : List (PolarizedQuadForm ℚ_[2] V)}
    {L₁ L₂ : List (V →ₗ[ℚ_[2]] ℚ_[2])}
    (hQ : ∀ q ∈ Q₁, q ∈ Q₂) (hL : ∀ φ ∈ L₁, φ ∈ L₂)
    {v : V} (hv : InCQLSubspace C Q₂ L₂ v) :
    InCQLSubspace C Q₁ L₁ v :=
  ⟨hv.1, fun q hq => hv.2.1 q (hQ q hq), fun φ hφ => hv.2.2 φ (hL φ hφ)⟩

/-- Adjoining `u` adds 4 quadratic constraints: `cubicQuad (C i) u` (`i < 3`) and
`quarticQuadSym M u u`. -/
noncomputable def extQuad {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V)) (u : V) :
    List (PolarizedQuadForm ℚ_[2] V) :=
  Q ++ [cubicQuad (C 0) u, cubicQuad (C 1) u, cubicQuad (C 2) u, quarticQuadSym M u u]

/-- Adjoining `u` adds `Q.length + 4` linear constraints: `q.polar u` (`q ∈ Q`),
`cubicLin (C i) u u` (`i < 3`), and `quarticLinSym M u u u`. -/
noncomputable def extLin {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V)) (L : List (V →ₗ[ℚ_[2]] ℚ_[2])) (u : V) :
    List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
  L ++ Q.map (fun q => q.polar u) ++
    [cubicLin (C 0) u u, cubicLin (C 1) u u, cubicLin (C 2) u u, quarticLinSym M u u u]

lemma extQuad_length {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V)) (u : V) :
    (extQuad M C Q u).length = Q.length + 4 := by
  simp [extQuad]

lemma extLin_length {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V)) (L : List (V →ₗ[ℚ_[2]] ℚ_[2])) (u : V) :
    (extLin M C Q L u).length = L.length + Q.length + 4 := by
  simp [extLin, Nat.add_assoc]

lemma sub_extQuad {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V)) (u : V) :
    ∀ q ∈ Q, q ∈ extQuad M C Q u := by
  intro q hq; simp [extQuad, hq]

lemma sub_extLin {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V)) (L : List (V →ₗ[ℚ_[2]] ℚ_[2])) (u : V) :
    ∀ φ ∈ L, φ ∈ extLin M C Q L u := by
  intro φ hφ; simp [extLin, hφ]

/-- **Subspace Span-Closure & Pair Skew-Orthogonality Lemma**:
if `u ∈ S(C, Q, L)` and `w ∈ S(C, extQuad u, extLin u)`, then `quarticLin M u u u w = 0`,
`quarticQuad M u u w = 0`, and every linear combination `y • u + z • w` lies in `S(C, Q, L)`. -/
lemma inCQLSubspace_comb {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V)) (L : List (V →ₗ[ℚ_[2]] ℚ_[2]))
    {u w : V} (hu : InCQLSubspace C Q L u)
    (hw : InCQLSubspace C (extQuad M C Q u) (extLin M C Q L u) w) :
    quarticLin M u u u w = 0 ∧
    quarticQuad M u u w = 0 ∧
    ∀ y z : ℚ_[2], InCQLSubspace C Q L (y • u + z • w) := by
  refine ⟨?_, ?_, ?_⟩
  · have hmem : quarticLinSym M u u u ∈ extLin M C Q L u := by simp [extLin]
    have h0 := hw.2.2 _ hmem
    rw [quarticLinSym_self] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  · have hmem : quarticQuadSym M u u ∈ extQuad M C Q u := by simp [extQuad]
    have h0 := hw.2.1 _ hmem
    rw [quarticQuadSym_self] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  · intro y z
    refine ⟨fun i => ?_, fun q hq => ?_, fun φ hφ => ?_⟩
    · have hcL : cubicLin (C i) u u w = 0 := by
        apply hw.2.2
        fin_cases i <;> simp [extLin]
      have hcQ : cubicQuad (C i) u w = 0 := by
        apply hw.2.1
        fin_cases i <;> simp [extQuad]
      rw [cubicEval_comb_of_orth (C i) hcL hcQ y z, hu.1 i, hw.1 i]
      ring
    · rw [q.map_add_polar, q.map_smul_sq, q.map_smul_sq]
      have hp : q.polar (y • u) (z • w) = 0 := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hpol0 : q.polar u w = 0 := by
          apply hw.2.2
          simp only [extLin, List.mem_append, List.mem_map]
          exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
        rw [hpol0]; ring
      rw [hp, hu.2.1 q hq, hw.2.1 q (sub_extQuad M C Q u q hq)]
      ring
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hu.2.2 φ hφ, hw.2.2 φ (sub_extLin M C Q L u φ hφ)]
      ring

/-- Existence of a level-normalized vector in `InCQLSubspace C Q L` whenever `(Q.length, L.length)`
is one of the four Stage 2A pairs `(6, 10), (10, 20), (14, 34), (18, 52)` and `2653 < n`. -/
lemma exists_norm_inCQLSubspace {n : ℕ} (hn : 2653 < n)
    (M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2]))
    (hNoZero : ∀ x : Fin n → ℚ_[2], x ≠ 0 → quarticEval M x ≠ 0)
    (C : Fin 3 → TrilinearForm ℚ_[2] (Fin n → ℚ_[2]))
    (Q : List (PolarizedQuadForm ℚ_[2] (Fin n → ℚ_[2])))
    (L : List ((Fin n → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2]))
    (hlen : (Q.length = 6 ∧ L.length = 10) ∨ (Q.length = 10 ∧ L.length = 20) ∨
      (Q.length = 14 ∧ L.length = 34) ∨ (Q.length = 18 ∧ L.length = 52)) :
    ∃ (v : Fin n → ℚ_[2]) (l : ℕ) (u_v : ℤ_[2]),
      v ≠ 0 ∧ InCQLSubspace C Q L v ∧ l < 4 ∧ ‖u_v‖ = 1 ∧
      quarticEval M v = (((2 : ℤ_[2]) ^ l * u_v : ℤ_[2]) : ℚ_[2]) := by
  have hbound : dyadicCQLBound 3 Q.length L.length ≤ 2653 := by
    rcases hlen with ⟨hq, hl⟩ | ⟨hq, hl⟩ | ⟨hq, hl⟩ | ⟨hq, hl⟩ <;> (rw [hq, hl]; decide)
  obtain ⟨v_raw, hv0, hvC, hvQ_idx, hvL⟩ :=
    cubicQuadLinBound_improved_padic_two 3 Q.length L.length
      (lt_of_le_of_lt hbound hn) C (fun q => Q.get q) L (le_refl _)
  have hv_in : InCQLSubspace C Q L v_raw := by
    refine ⟨hvC, fun q hq => ?_, hvL⟩
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hq
    have h0 := hvQ_idx idx
    rwa [hidx] at h0
  obtain ⟨q_exp, l, u_v, hl, hu_v, hsq_ne, hfv'⟩ :=
    quartic_level_normalize M (hNoZero v_raw hv0)
  let v := ((2 : ℚ_[2]) ^ (-q_exp)) • v_raw
  exact ⟨v, l, u_v, smul_ne_zero hsq_ne hv0, inCQLSubspace_smul hv_in _, hl, hu_v, hfv'⟩

/-- Predicate asserting that `InCQLSubspace C Q L` contains a vector normalized at level `l`. -/
def HasNormLevel {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V)
    (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q : List (PolarizedQuadForm ℚ_[2] V))
    (L : List (V →ₗ[ℚ_[2]] ℚ_[2])) (l : ℕ) : Prop :=
  ∃ (v : V) (u_v : ℤ_[2]),
    InCQLSubspace C Q L v ∧ ‖u_v‖ = 1 ∧
    quarticEval M v = (((2 : ℤ_[2]) ^ l * u_v : ℤ_[2]) : ℚ_[2])

lemma hasNormLevel_mono {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    {C : Fin 3 → TrilinearForm ℚ_[2] V}
    {Q₁ Q₂ : List (PolarizedQuadForm ℚ_[2] V)}
    {L₁ L₂ : List (V →ₗ[ℚ_[2]] ℚ_[2])}
    (hQ : ∀ q ∈ Q₁, q ∈ Q₂) (hL : ∀ φ ∈ L₁, φ ∈ L₂) {l : ℕ}
    (h : HasNormLevel M C Q₂ L₂ l) :
    HasNormLevel M C Q₁ L₁ l := by
  rcases h with ⟨v, u_v, hv, hu_v, hev⟩
  exact ⟨v, u_v, inCQLSubspace_mono hQ hL hv, hu_v, hev⟩

/-- Any nonzero dyadic integer evaluation `quarticEval M v = (q : ℚ_[2])` (`q = 2^m * u_q`,
`‖u_q‖ = 1`) of a vector `v ∈ InCQLSubspace C Q L` witnesses `HasNormLevel M C Q L (m % 4)`. -/
lemma hasNormLevel_mod_four_of_pow_eval {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    {C : Fin 3 → TrilinearForm ℚ_[2] V}
    {Q : List (PolarizedQuadForm ℚ_[2] V)}
    {L : List (V →ₗ[ℚ_[2]] ℚ_[2])}
    {v : V} (hv : InCQLSubspace C Q L v)
    (m : ℕ) {u_q : ℤ_[2]} (hu_q : ‖u_q‖ = 1)
    (hev : quarticEval M v = (((2 : ℤ_[2]) ^ m * u_q : ℤ_[2]) : ℚ_[2])) :
    HasNormLevel M C Q L (m % 4) := by
  let k : ℕ := m / 4
  let l : ℕ := m % 4
  have hm_eq : m = 4 * k + l := (Nat.div_add_mod m 4).symm
  let sc : ℚ_[2] := (2 : ℚ_[2]) ^ (-(k : ℤ))
  refine ⟨sc • v, u_q, inCQLSubspace_smul hv sc, hu_q, ?_⟩
  have hev' : quarticEval M v = (((2 : ℤ_[2]) ^ (4 * k + l) * u_q : ℤ_[2]) : ℚ_[2]) := by
    rwa [hm_eq] at hev
  change quarticEval M (sc • v) = (((2 : ℤ_[2]) ^ l * u_q : ℤ_[2]) : ℚ_[2])
  rw [quarticEval_smul, hev']
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have hsc4 : sc ^ 4 * (2 : ℚ_[2]) ^ (4 * k) = 1 := by
    dsimp [sc]
    have hp : ((2 : ℚ_[2]) ^ (-(k : ℤ))) ^ 4 = (2 : ℚ_[2]) ^ (-(4 * (k : ℤ))) := by
      rw [← zpow_natCast ((2 : ℚ_[2]) ^ (-(k : ℤ))) 4, ← zpow_mul]
      congr 1; push_cast; ring
    rw [hp, ← zpow_natCast (2 : ℚ_[2]) (4 * k), ← zpow_add₀ h2_ne]
    have : -(4 * (k : ℤ)) + ((4 * k : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [this, zpow_zero]
  have hsplit_q : (((2 : ℤ_[2]) ^ (4 * k + l) * u_q : ℤ_[2]) : ℚ_[2]) =
      (2 : ℚ_[2]) ^ (4 * k) * (((2 : ℤ_[2]) ^ l * u_q : ℤ_[2]) : ℚ_[2]) := by
    have hz : (2 : ℤ_[2]) ^ (4 * k + l) * u_q = (2 : ℤ_[2]) ^ (4 * k) * ((2 : ℤ_[2]) ^ l * u_q) := by
      rw [pow_add, mul_assoc]
    have hq := congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) hz
    push_cast at hq ⊢
    have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2coe] at hq ⊢
    exact hq
  calc sc ^ 4 * (((2 : ℤ_[2]) ^ (4 * k + l) * u_q : ℤ_[2]) : ℚ_[2])
      = (sc ^ 4 * (2 : ℚ_[2]) ^ (4 * k)) * (((2 : ℤ_[2]) ^ l * u_q : ℤ_[2]) : ℚ_[2]) := by
        rw [hsplit_q]; ring
    _ = (((2 : ℤ_[2]) ^ l * u_q : ℤ_[2]) : ℚ_[2]) := by rw [hsc4, one_mul]

/-- Initial `(Q₃, L₃)` orthogonality extraction against `B : NormOrthTuple M 3`. -/
lemma inCQLSubspace_base_orth {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (e : Fin 3 → V) {v : V}
    (hv : InCQLSubspace (fun i => quarticCubic M (e i))
      (sortedQuadList M e) (sortedLinList M e) v) :
    (∀ i : Fin 3, cubicEval (quarticCubic M (e i)) v = 0) ∧
    (∀ i j : Fin 3, i.1 ≤ j.1 → quarticQuadSym M (e i) (e j) v = 0) ∧
    (∀ i j l : Fin 3, i.1 ≤ j.1 → j.1 ≤ l.1 → quarticLinSym M (e i) (e j) (e l) v = 0) := by
  refine ⟨hv.1, fun i j hij => ?_, fun i j l hij hjl => ?_⟩
  · apply hv.2.1
    simp only [sortedQuadList, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨i, j, hij, rfl⟩
  · apply hv.2.2
    simp only [sortedLinList, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨i, j, hij, l, hjl, rfl⟩

/-- Splitting and nonvanishing of `(∑ c_i • B.vec i) + v` for any `v` in the initial `(Q₃, L₃)`
subspace with `quarticEval M v ≠ 0`. -/
lemma base_split_and_nz {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} (B : NormOrthTuple M 3) {v : V}
    (hv : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) v)
    (hv_nz : quarticEval M v ≠ 0) (c : Fin 3 → ℚ_[2]) :
    ((∑ i : Fin 3, c i • B.vec i) + v ≠ 0) ∧
    quarticEval M ((∑ i : Fin 3, c i • B.vec i) + v) =
      (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M v := by
  obtain ⟨hvC, hvQ, hvL⟩ := inCQLSubspace_base_orth M B.vec hv
  constructor
  · intro hzero
    let e4 : Fin 4 → V := Fin.snoc B.vec v
    let c4 : Fin 4 → ℚ_[2] := Fin.snoc c 1
    have hsum4 : ∑ i : Fin 4, c4 i • e4 i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [c4, e4, Fin.snoc_castSucc, Fin.snoc_last, one_smul]
      exact hzero
    have hli := linearIndependent_of_quarticLinSym_zero M e4
      (fun i => by
        refine Fin.lastCases ?_ ?_ i
        · dsimp only [e4]; rw [Fin.snoc_last]; exact hv_nz
        · intro j
          dsimp only [e4]; rw [Fin.snoc_castSucc]
          intro h0
          have hev := B.eval_eq j
          rw [h0] at hev
          have hz : ((2 : ℤ_[2]) ^ (B.lvl j) * B.unit j : ℤ_[2]) = 0 := Subtype.ext hev.symm
          have hn : ‖((2 : ℤ_[2]) ^ (B.lvl j) * B.unit j : ℤ_[2])‖ =
              (1 / 2 : ℝ) ^ (B.lvl j) := by
            rw [norm_mul, norm_pow, dyadic_norm_two_int, B.unit_norm j, mul_one]
          rw [hz, norm_zero] at hn
          have : (0 : ℝ) < (1 / 2 : ℝ) ^ (B.lvl j) := by positivity
          linarith)
      (fun i j hij => by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj | hj
        · have hi : i.1 < 3 := lt_trans hij hj
          have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          have hj_eq : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
          have hei : e4 i = B.vec ⟨i.1, hi⟩ :=
            (congr_arg e4 hi_eq).trans (Fin.snoc_castSucc _ _ _)
          have hej : e4 j = B.vec ⟨j.1, hj⟩ :=
            (congr_arg e4 hj_eq).trans (Fin.snoc_castSucc _ _ _)
          rw [hei, hej]
          exact B.orth.lin ⟨i.1, hi⟩ ⟨i.1, hi⟩ ⟨i.1, hi⟩ ⟨j.1, hj⟩ (le_refl _) (le_refl _) hij
        · have hi : i.1 < 3 := by omega
          have hi_eq : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
          have hj_eq : j = Fin.last 3 := Fin.ext hj
          have hei : e4 i = B.vec ⟨i.1, hi⟩ :=
            (congr_arg e4 hi_eq).trans (Fin.snoc_castSucc _ _ _)
          have hej : e4 j = v := (congr_arg e4 hj_eq).trans (Fin.snoc_last _ _)
          rw [hei, hej]
          exact hvL ⟨i.1, hi⟩ ⟨i.1, hi⟩ ⟨i.1, hi⟩ (le_refl _) (le_refl _))
      c4 hsum4
    have hlast : c4 (Fin.last 3) = 0 := hli (Fin.last 3)
    simp only [c4, Fin.snoc_last] at hlast
    exact one_ne_zero hlast
  · rw [quarticEval_add_of_span_orth M B.vec c v hvC hvQ hvL,
      quarticEval_completelyOrthogonal M B.orth c]

/-- 5-vector combination helper for `(B.vec 0, B.vec 1, B.vec 2, u, w)` where `u ∈ S(C, Q, L)` and
`w ∈ S(C, extQuad u, extLin u)` with `Q₃ ⊆ Q` and `L₃ ⊆ L`. -/
lemma pair_comb_split_and_nz {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    {Q : List (PolarizedQuadForm ℚ_[2] V)}
    {L : List (V →ₗ[ℚ_[2]] ℚ_[2])}
    (hQ : ∀ q ∈ sortedQuadList M B.vec, q ∈ Q)
    (hL : ∀ φ ∈ sortedLinList M B.vec, φ ∈ L)
    {u w : V}
    (hu : InCQLSubspace (fun i => quarticCubic M (B.vec i)) Q L u)
    (hw : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) Q u)
      (extLin M (fun i => quarticCubic M (B.vec i)) Q L u) w)
    (hu_nz : quarticEval M u ≠ 0) (hw_nz : quarticEval M w ≠ 0)
    (y z : ℚ_[2]) (hyz : y ≠ 0 ∨ z ≠ 0) :
    (y • u + z • w ≠ 0) ∧
    InCQLSubspace (fun i => quarticCubic M (B.vec i)) Q L (y • u + z • w) ∧
    (∀ c : Fin 3 → ℚ_[2], (∑ i : Fin 3, c i • B.vec i) + (y • u + z • w) ≠ 0) ∧
    (∀ c : Fin 3 → ℚ_[2],
      quarticEval M ((∑ i : Fin 3, c i • B.vec i) + (y • u + z • w)) =
        (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) +
          (y ^ 4 * quarticEval M u +
            y * z ^ 3 * cubicEval (quarticCubic M u) w +
            z ^ 4 * quarticEval M w)) := by
  obtain ⟨hlin_uw, hquad_uw, hcomb_in⟩ :=
    inCQLSubspace_comb M (fun i => quarticCubic M (B.vec i)) Q L hu hw
  have hcomb_nz_vec : y • u + z • w ≠ 0 := by
    intro h0
    let e2 : Fin 2 → V := ![u, w]
    have hli := linearIndependent_of_quarticLinSym_zero M e2
      (fun i => by fin_cases i; exact hu_nz; exact hw_nz)
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd hij (by decide)
        · change quarticLinSym M u u u w = 0
          rw [quarticLinSym_self, hlin_uw, mul_zero]
        · exact absurd hij (by decide)
        · exact absurd hij (by decide))
      ![y, z]
      (by simpa [Fin.sum_univ_two, e2] using h0)
    rcases hyz with hy | hz
    · exact hy (hli 0)
    · exact hz (hli 1)
  have hcomb_ev_nz : quarticEval M (y • u + z • w) ≠ 0 := hNoZero _ hcomb_nz_vec
  have hcomb_in3 : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) (y • u + z • w) :=
    inCQLSubspace_mono hQ hL (hcomb_in y z)
  refine ⟨hcomb_nz_vec, hcomb_in y z, fun c => (base_split_and_nz B hcomb_in3 hcomb_ev_nz c).1,
    fun c => ?_⟩
  rw [(base_split_and_nz B hcomb_in3 hcomb_ev_nz c).2,
    quarticEval_skew_pair M hlin_uw hquad_uw y z]

/-- Helper converting a base triple `B` of levels `(0, 1, 2)` into explicit `ℚ_[2]` evaluations
`(u₀ : ℚ_[2])`, `((2 * u₁ : ℤ_[2]) : ℚ_[2])`, `((4 * u₂ : ℤ_[2]) : ℚ_[2])`. -/
lemma base012_eval_forms {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2) :
    quarticEval M (B.vec 0) = (B.unit 0 : ℚ_[2]) ∧
    quarticEval M (B.vec 1) = ((2 * B.unit 1 : ℤ_[2]) : ℚ_[2]) ∧
    quarticEval M (B.vec 2) = ((4 * B.unit 2 : ℤ_[2]) : ℚ_[2]) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := B.eval_eq 0; rw [hB0] at h; simpa using h
  · have h := B.eval_eq 1; rw [hB1] at h
    have hp : (2 : ℤ_[2]) ^ 1 * B.unit 1 = 2 * B.unit 1 := by ring
    rwa [hp] at h
  · have h := B.eval_eq 2; rw [hB2] at h
    have hp : (2 : ℤ_[2]) ^ 2 * B.unit 2 = 4 * B.unit 2 := by ring
    rwa [hp] at h

/-- **Stage 2A — `Case L0`**:
if `u ∈ S(C, Q, L)` and `w ∈ S(C, extQuad u, extLin u)` both have normalized level `0`, and
`S(C, Q, L)` has no vectors of normalized levels `1, 2, 3`, we contradict `hNoZero`. -/
lemma resolve_pair_level0 {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {Q : List (PolarizedQuadForm ℚ_[2] V)}
    {L : List (V →ₗ[ℚ_[2]] ℚ_[2])}
    (hQ : ∀ q ∈ sortedQuadList M B.vec, q ∈ Q)
    (hL : ∀ φ ∈ sortedLinList M B.vec, φ ∈ L)
    (hNo1 : ¬ HasNormLevel M (fun i => quarticCubic M (B.vec i)) Q L 1)
    (hNo2 : ¬ HasNormLevel M (fun i => quarticCubic M (B.vec i)) Q L 2)
    (hNo3 : ¬ HasNormLevel M (fun i => quarticCubic M (B.vec i)) Q L 3)
    {u w : V} {u_u u_w : ℤ_[2]} (hu_u : ‖u_u‖ = 1) (hu_w : ‖u_w‖ = 1)
    (hu : InCQLSubspace (fun i => quarticCubic M (B.vec i)) Q L u)
    (hw : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) Q u)
      (extLin M (fun i => quarticCubic M (B.vec i)) Q L u) w)
    (hev_u : quarticEval M u = (((2 : ℤ_[2]) ^ 0 * u_u : ℤ_[2]) : ℚ_[2]))
    (hev_w : quarticEval M w = (((2 : ℤ_[2]) ^ 0 * u_w : ℤ_[2]) : ℚ_[2])) :
    False := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  obtain ⟨hlin_uw, hquad_uw, _⟩ :=
    inCQLSubspace_comb M (fun i => quarticCubic M (B.vec i)) Q L hu hw
  have hu_nz : quarticEval M u ≠ 0 := by
    rw [hev_u]; simp only [pow_zero, one_mul]
    intro h0; have hz : u_u = 0 := Subtype.ext h0; rw [hz, norm_zero] at hu_u; norm_num at hu_u
  have hw_nz : quarticEval M w ≠ 0 := by
    rw [hev_w]; simp only [pow_zero, one_mul]
    intro h0; have hz : u_w = 0 := Subtype.ext h0; rw [hz, norm_zero] at hu_w; norm_num at hu_w
  have hev_u' : quarticEval M u = (u_u : ℚ_[2]) := by simpa using hev_u
  have hev_w' : quarticEval M w = (u_w : ℚ_[2]) := by simpa using hev_w
  obtain ⟨cz, hcz_eq, _⟩ :=
    pairwise_cubic_val_dvd M hNoZero (by decide) (by decide) hu_u hu_w hev_u hev_w hlin_uw hquad_uw
  obtain ⟨ku, hku⟩ := (dyadic_unit_iff_odd u_u).mp hu_u
  obtain ⟨kw, hkw⟩ := (dyadic_unit_iff_odd u_w).mp hu_w
  rcases dyadic_int_even_or_odd cz with ⟨d, hcz_ev⟩ | ⟨kc, hcz_odd⟩
  · -- `cz = 2 * d` is EVEN: for both `ε = 1` and `ε = -1`, `u_u + ε * cz + u_w` is divisible by `16`!
    have hdvd16 : ∀ ε : ℤ_[2], (ε = 1 ∨ ε = -1) →
        ∃ m_q : ℤ_[2], u_u + ε * cz + u_w = 16 * m_q := by
      intro ε hε
      have hε_ne : (ε : ℚ_[2]) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hε3 : ε ^ 3 = ε := by rcases hε with rfl | rfl <;> norm_num
      have hε4 : ε ^ 4 = 1 := by rcases hε with rfl | rfl <;> norm_num
      obtain ⟨hv_nz, hv_in, _, hv_split⟩ :=
        pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz 1 (ε : ℚ_[2]) (Or.inl one_ne_zero)
      let q_ε : ℤ_[2] := u_u + ε * cz + u_w
      have hev_v : quarticEval M ((1 : ℚ_[2]) • u + (ε : ℚ_[2]) • w) = (q_ε : ℚ_[2]) := by
        have hs := hv_split 0
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
          zero_pow (by decide : 4 ≠ 0), zero_mul] at hs
        rw [hs, hev_u', hev_w', hcz_eq]
        have hz : u_u + ε ^ 3 * cz + ε ^ 4 * u_w = q_ε := by
          dsimp [q_ε]; rw [hε3, hε4]; ring
        have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
        push_cast at hq
        linear_combination hq
      have hq_ne : q_ε ≠ 0 := by
        intro h0; apply hNoZero _ hv_nz; rw [hev_v, h0, PadicInt.coe_zero]
      obtain ⟨m, u_q, hu_q, hq_pow⟩ := exists_dyadic_int_eq_two_pow_mul_unit hq_ne
      have hhas := hasNormLevel_mod_four_of_pow_eval hv_in m hu_q (by rw [hev_v, hq_pow])
      have hm_mod : m % 4 = 0 := by
        have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
        have hc : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hc with h0 | h1 | h2 | h3
        · exact h0
        · rw [h1] at hhas; exact absurd hhas hNo1
        · rw [h2] at hhas; exact absurd hhas hNo2
        · rw [h3] at hhas; exact absurd hhas hNo3
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero, one_mul] at hq_pow
        have heven : (2 : ℤ_[2]) ^ 1 ∣ q_ε :=
          ⟨ku + kw + 1 + ε * d, by dsimp [q_ε]; rw [hku, hkw, hcz_ev]; ring⟩
        have hle : ‖q_ε‖ ≤ (1 / 2 : ℝ) := by
          simpa using (padicInt_two_pow_dvd_iff_norm_le 1 q_ε).mp heven
        rw [hq_pow, hu_q] at hle
        linarith
      have hm_ge4 : 4 ≤ m := by omega
      refine ⟨(2 : ℤ_[2]) ^ (m - 4) * u_q, ?_⟩
      have hexp : m = 4 + (m - 4) := by omega
      have hpow_m : (2 : ℤ_[2]) ^ m = (2 : ℤ_[2]) ^ (4 + (m - 4)) := congr_arg _ hexp
      calc u_u + ε * cz + u_w = (2 : ℤ_[2]) ^ m * u_q := hq_pow
        _ = (2 : ℤ_[2]) ^ (4 + (m - 4)) * u_q := by rw [hpow_m]
        _ = 16 * ((2 : ℤ_[2]) ^ (m - 4) * u_q) := by rw [pow_add]; ring
    obtain ⟨m_plus, hplus⟩ := hdvd16 1 (Or.inl rfl)
    obtain ⟨m_minus, hminus⟩ := hdvd16 (-1) (Or.inr rfl)
    have hcz8 : cz = 8 * (m_plus - m_minus) := by
      have h2cz : 2 * cz = 2 * (8 * (m_plus - m_minus)) := by
        linear_combination hplus - hminus
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) h2cz
      push_cast at hq
      have hq' : (cz : ℚ_[2]) = ((8 * (m_plus - m_minus) : ℤ_[2]) : ℚ_[2]) := by
        push_cast
        exact mul_left_cancel₀ (by norm_num : (2 : ℚ_[2]) ≠ 0) hq
      exact Subtype.ext hq'
    -- Dumke Hensel on `u_u * X^4 + cz * X + u_w` at `X = 1`!
    obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u_u 0 0 cz u_w 1 (by
      right
      have hval : u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + u_w = 16 * m_plus := by
        linear_combination hplus
      have hval_le : ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + u_w‖ ≤ (1 / 16 : ℝ) := by
        rw [hval]
        have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (16 * m_plus) := ⟨m_plus, by ring⟩
        have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
        rw [← hp]
        exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd
      have hder_eq : 4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + cz =
          (2 : ℤ_[2]) ^ 2 * (1 + 2 * (ku + (m_plus - m_minus))) := by
        rw [hku, hcz8]; ring
      have hu_d : ‖(1 + 2 * (ku + (m_plus - m_minus)) : ℤ_[2])‖ = 1 :=
        (dyadic_unit_iff_odd _).mpr ⟨ku + (m_plus - m_minus), rfl⟩
      have hder_norm : ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + cz‖ = (1 / 4 : ℝ) := by
        rw [hder_eq, norm_mul, norm_pow, dyadic_norm_two_int, hu_d]; norm_num
      refine ⟨by rw [hder_norm]; linarith, by rw [hder_norm]; norm_num,
        by rw [hder_norm]; norm_num, ⟨3 * u_u, by ring⟩⟩)
    obtain ⟨hv_nz, _, _, hv_split⟩ :=
      pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
    have hs := hv_split 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      zero_pow (by decide : 4 ≠ 0), zero_mul] at hs
    have h0_ev : quarticEval M ((z : ℚ_[2]) • u + (1 : ℚ_[2]) • w) = 0 := by
      rw [hs, hev_u', hev_w', hcz_eq]
      have hzz : (((u_u * z ^ 4 + cz * z + u_w : ℤ_[2]) : ℚ_[2])) = 0 := by
        have : u_u * z ^ 4 + cz * z + u_w = 0 := by linear_combination hz
        rw [this, PadicInt.coe_zero]
      push_cast at hzz
      linear_combination hzz
    exact hNoZero _ hv_nz h0_ev
  · -- `cz = 1 + 2 * kc` is ODD: classical Hensel on `1 • B.vec 0 + X • u + 1 • w` at `X = 1`!
    obtain ⟨k₀, hk₀⟩ := (dyadic_unit_iff_odd (B.unit 0)).mp (B.unit_norm 0)
    obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u_u 0 0 cz (B.unit 0 + u_w) 1 (by
      left
      have hval_ev : (2 : ℤ_[2]) ^ 1 ∣
          (u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + (B.unit 0 + u_w)) :=
        ⟨ku + kc + k₀ + kw + 2, by rw [hku, hcz_odd, hk₀, hkw]; ring⟩
      have hval_le : ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + (B.unit 0 + u_w)‖ ≤
          (1 / 2 : ℝ) := by
        simpa using (padicInt_two_pow_dvd_iff_norm_le 1 _).mp hval_ev
      have hder_unit : ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + cz‖ = 1 :=
        (dyadic_unit_iff_odd _).mpr ⟨2 * u_u + kc, by rw [hcz_odd]; ring⟩
      calc ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + cz * 1 + (B.unit 0 + u_w)‖
          ≤ 1 / 2 := hval_le
        _ < ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + cz‖ ^ 2 := by
            rw [hder_unit]; norm_num)
    obtain ⟨_, _, hv_nz3, hv_split⟩ :=
      pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
    let c3 : Fin 3 → ℚ_[2] := ![1, 0, 0]
    have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
        ((z : ℚ_[2]) • u + (1 : ℚ_[2]) • w)) = 0 := by
      rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev_u', hev_w', hcz_eq]
      change ((1 : ℚ_[2]) ^ 4 * (B.unit 0 : ℚ_[2]) +
          (0 : ℚ_[2]) ^ 4 * ((2 * B.unit 1 : ℤ_[2]) : ℚ_[2]) +
          (0 : ℚ_[2]) ^ 4 * ((4 * B.unit 2 : ℤ_[2]) : ℚ_[2])) +
        ((z : ℚ_[2]) ^ 4 * (u_u : ℚ_[2]) +
          (z : ℚ_[2]) * (1 : ℚ_[2]) ^ 3 * (cz : ℚ_[2]) +
          (1 : ℚ_[2]) ^ 4 * (u_w : ℚ_[2])) = 0
      have hzz : (((u_u * z ^ 4 + cz * z + (B.unit 0 + u_w) : ℤ_[2]) : ℚ_[2])) = 0 := by
        have : u_u * z ^ 4 + cz * z + (B.unit 0 + u_w) = 0 := by linear_combination hz
        rw [this, PadicInt.coe_zero]
      push_cast at hzz
      linear_combination hzz
    exact hNoZero _ (hv_nz3 c3) h0_ev

/-- **Stage 2A — `Case L1`**:
if `u ∈ S(C, Q, L)` and `w ∈ S(C, extQuad u, extLin u)` both have normalized level `1`, and
`S(C, Q, L)` has no vectors of normalized levels `2, 3`, we contradict `hNoZero`. -/
lemma resolve_pair_level1 {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {Q : List (PolarizedQuadForm ℚ_[2] V)}
    {L : List (V →ₗ[ℚ_[2]] ℚ_[2])}
    (hQ : ∀ q ∈ sortedQuadList M B.vec, q ∈ Q)
    (hL : ∀ φ ∈ sortedLinList M B.vec, φ ∈ L)
    (hNo2 : ¬ HasNormLevel M (fun i => quarticCubic M (B.vec i)) Q L 2)
    (hNo3 : ¬ HasNormLevel M (fun i => quarticCubic M (B.vec i)) Q L 3)
    {u w : V} {u_u u_w : ℤ_[2]} (hu_u : ‖u_u‖ = 1) (hu_w : ‖u_w‖ = 1)
    (hu : InCQLSubspace (fun i => quarticCubic M (B.vec i)) Q L u)
    (hw : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) Q u)
      (extLin M (fun i => quarticCubic M (B.vec i)) Q L u) w)
    (hev_u : quarticEval M u = (((2 : ℤ_[2]) ^ 1 * u_u : ℤ_[2]) : ℚ_[2]))
    (hev_w : quarticEval M w = (((2 : ℤ_[2]) ^ 1 * u_w : ℤ_[2]) : ℚ_[2])) :
    False := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  obtain ⟨hlin_uw, hquad_uw, _⟩ :=
    inCQLSubspace_comb M (fun i => quarticCubic M (B.vec i)) Q L hu hw
  have hu_nz : quarticEval M u ≠ 0 := by
    rw [hev_u]
    intro h0
    have hz : ((2 : ℤ_[2]) ^ 1 * u_u : ℤ_[2]) = 0 := Subtype.ext h0
    have hn : ‖((2 : ℤ_[2]) ^ 1 * u_u : ℤ_[2])‖ = (1 / 2 : ℝ) := by
      rw [norm_mul, norm_pow, dyadic_norm_two_int, hu_u]; norm_num
    rw [hz, norm_zero] at hn; norm_num at hn
  have hw_nz : quarticEval M w ≠ 0 := by
    rw [hev_w]
    intro h0
    have hz : ((2 : ℤ_[2]) ^ 1 * u_w : ℤ_[2]) = 0 := Subtype.ext h0
    have hn : ‖((2 : ℤ_[2]) ^ 1 * u_w : ℤ_[2])‖ = (1 / 2 : ℝ) := by
      rw [norm_mul, norm_pow, dyadic_norm_two_int, hu_w]; norm_num
    rw [hz, norm_zero] at hn; norm_num at hn
  obtain ⟨cz, hcz_eq, hcz_dvd2⟩ :=
    pairwise_cubic_val_dvd M hNoZero (by decide) (by decide) hu_u hu_w hev_u hev_w hlin_uw hquad_uw
  have hdiv1 : ((1 + 3 * 1 + 1) / 4 : ℕ) = 1 := by decide
  rw [hdiv1, pow_one] at hcz_dvd2
  rcases hcz_dvd2 with ⟨d, hcz2⟩
  obtain ⟨ku, hku⟩ := (dyadic_unit_iff_odd u_u).mp hu_u
  obtain ⟨kw, hkw⟩ := (dyadic_unit_iff_odd u_w).mp hu_w
  -- Helper evaluating `(y : ℚ_[2]) • u + (z : ℚ_[2]) • w` for `(y, z : ℤ_[2])`:
  have heval_pair_int : ∀ (y z : ℤ_[2]), ((y : ℚ_[2]) ≠ 0 ∨ (z : ℚ_[2]) ≠ 0) →
      InCQLSubspace (fun i => quarticCubic M (B.vec i)) Q L ((y : ℚ_[2]) • u + (z : ℚ_[2]) • w) ∧
      quarticEval M ((y : ℚ_[2]) • u + (z : ℚ_[2]) • w) =
        (((y ^ 4 * (2 * u_u) + y * z ^ 3 * cz + z ^ 4 * (2 * u_w) : ℤ_[2]) : ℚ_[2])) := by
    intro y z hyz
    obtain ⟨_, h_in, _, h_sp⟩ :=
      pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz (y : ℚ_[2]) (z : ℚ_[2]) hyz
    refine ⟨h_in, ?_⟩
    have hs := h_sp 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      zero_pow (by decide : 4 ≠ 0), zero_mul] at hs
    rw [hs, hev_u, hev_w, hcz_eq]
    push_cast
    have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2coe]
    ring
  rcases dyadic_int_even_or_odd d with ⟨d₁, hd_ev⟩ | ⟨kd, hd_odd⟩
  · -- `d = 2 * d₁`, so `cz = 4 * d₁`:
    rcases dyadic_int_even_or_odd d₁ with ⟨d₂, hd₁_ev⟩ | ⟨kd₁, hd₁_odd⟩
    · -- `d₁ = 2 * d₂`, so `cz = 8 * d₂`:
      -- First prove `u_u + u_w = 4 * s` (else `u + w` has level `2`!):
      obtain ⟨s, huw_4s⟩ : ∃ s : ℤ_[2], u_u + u_w = 4 * s := by
        rcases dyadic_int_even_or_odd (ku + kw + 1) with ⟨s, hs⟩ | ⟨ks, hs⟩
        · exact ⟨s, by rw [hku, hkw]; linear_combination 2 * hs⟩
        · exfalso
          obtain ⟨h_in, h_ev⟩ := heval_pair_int 1 1 (Or.inl one_ne_zero)
          have huw2 : u_u + u_w = 2 * (1 + 2 * ks) := by
            rw [hku, hkw]; linear_combination 2 * hs
          apply hNo2 ⟨_, 1 + 2 * (ks + d₂), h_in,
            (dyadic_unit_iff_odd _).mpr ⟨ks + d₂, rfl⟩,
            h_ev.trans (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by
              linear_combination 2 * huw2 + hcz2 + 2 * hd_ev + 4 * hd₁_ev))⟩
      rcases dyadic_int_even_or_odd d₂ with ⟨d₃, hd₂_ev⟩ | ⟨kd₂, hd₂_odd⟩
      · -- `d₂ = 2 * d₃`, so `cz = 16 * d₃`:
        -- First `s` must be EVEN (`s = 2 * s'`), else `u + w` has level `3`!
        obtain ⟨s', hs_ev⟩ : ∃ s' : ℤ_[2], s = 2 * s' := by
          rcases dyadic_int_even_or_odd s with ⟨s', hs'⟩ | ⟨ks, hs_odd⟩
          · exact ⟨s', hs'⟩
          · exfalso
            obtain ⟨h_in, h_ev⟩ := heval_pair_int 1 1 (Or.inl one_ne_zero)
            apply hNo3 ⟨_, 1 + 2 * (ks + d₃), h_in,
              (dyadic_unit_iff_odd _).mpr ⟨ks + d₃, rfl⟩,
              h_ev.trans (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by
                linear_combination 2 * huw_4s + 8 * hs_odd + hcz2 + 2 * hd_ev + 4 * hd₁_ev +
                  8 * hd₂_ev))⟩
        -- Now `2 * u_u + cz + 2 * u_w = 16 * (s' + d₃)` is divisible by `16^1`!
        have hS16 : (16 : ℤ_[2]) ^ 1 ∣ (2 * u_u + cz + 2 * u_w) :=
          ⟨s' + d₃, by
            linear_combination 2 * huw_4s + 8 * hs_ev + hcz2 + 2 * hd_ev + 4 * hd₁_ev + 8 * hd₂_ev⟩
        obtain ⟨a₀, a₁, a₂, r_pref, hr_pref⟩ :=
          exists_prefix_cancel (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) 1 hS16
        let c₀_poly : ℤ_[2] := 64 * r_pref - u_u - 8 * d₃
        have h2_c0 : 2 * c₀_poly =
            (B.unit 0 * a₀ ^ 4 + 2 * B.unit 1 * a₁ ^ 4 + 4 * B.unit 2 * a₂ ^ 4) + 2 * u_w := by
          dsimp [c₀_poly]
          linear_combination -hr_pref + hcz2 + 2 * hd_ev + 4 * hd₁_ev + 8 * hd₂_ev
        obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u_u 0 0 (8 * d₃) c₀_poly 1 (by
          left
          have hval : u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (8 * d₃) * 1 + c₀_poly = 64 * r_pref := by
            dsimp [c₀_poly]; ring
          have hval_le : ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (8 * d₃) * 1 + c₀_poly‖ ≤
              (1 / 64 : ℝ) := by
            rw [hval]
            have hdvd : (2 : ℤ_[2]) ^ 6 ∣ (64 * r_pref) := ⟨r_pref, by ring⟩
            have hp : ((1 / 2 : ℝ) ^ 6) = (1 / 64 : ℝ) := by norm_num
            rw [← hp]
            exact (padicInt_two_pow_dvd_iff_norm_le 6 _).mp hdvd
          have hder_eq : 4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 8 * d₃ =
              (2 : ℤ_[2]) ^ 2 * (1 + 2 * (ku + d₃)) := by
            rw [hku]; ring
          have hu_d : ‖(1 + 2 * (ku + d₃) : ℤ_[2])‖ = 1 :=
            (dyadic_unit_iff_odd _).mpr ⟨ku + d₃, rfl⟩
          have hder_norm : ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 8 * d₃‖ = (1 / 4 : ℝ) := by
            rw [hder_eq, norm_mul, norm_pow, dyadic_norm_two_int, hu_d]; norm_num
          calc ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (8 * d₃) * 1 + c₀_poly‖
              ≤ 1 / 64 := hval_le
            _ < ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 8 * d₃‖ ^ 2 := by
                rw [hder_norm]; norm_num)
        obtain ⟨_, _, hv_nz5, hv_split⟩ :=
          pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz
            (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
        let c3 : Fin 3 → ℚ_[2] := ![(a₀ : ℚ_[2]), (a₁ : ℚ_[2]), (a₂ : ℚ_[2])]
        have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
            ((z : ℚ_[2]) • u + (1 : ℚ_[2]) • w)) = 0 := by
          rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev_u, hev_w, hcz_eq]
          change ((a₀ : ℚ_[2]) ^ 4 * (B.unit 0 : ℚ_[2]) +
              (a₁ : ℚ_[2]) ^ 4 * ((2 * B.unit 1 : ℤ_[2]) : ℚ_[2]) +
              (a₂ : ℚ_[2]) ^ 4 * ((4 * B.unit 2 : ℤ_[2]) : ℚ_[2])) +
            ((z : ℚ_[2]) ^ 4 * (((2 : ℤ_[2]) ^ 1 * u_u : ℤ_[2]) : ℚ_[2]) +
              (z : ℚ_[2]) * (1 : ℚ_[2]) ^ 3 * (cz : ℚ_[2]) +
              (1 : ℚ_[2]) ^ 4 * (((2 : ℤ_[2]) ^ 1 * u_w : ℤ_[2]) : ℚ_[2])) = 0
          have htot_z : (a₀ ^ 4 * B.unit 0 + a₁ ^ 4 * (2 * B.unit 1) + a₂ ^ 4 * (4 * B.unit 2)) +
              (z ^ 4 * (2 * u_u) + z * cz + 2 * u_w) = 0 := by
            have hcz16 : cz = 16 * d₃ := by
              linear_combination hcz2 + 2 * hd_ev + 4 * hd₁_ev + 8 * hd₂_ev
            have hzz : u_u * z ^ 4 + 8 * d₃ * z + c₀_poly = 0 := by linear_combination hz
            linear_combination 2 * hzz - h2_c0 + z * hcz16
          have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) htot_z
          rw [PadicInt.coe_zero] at hq
          push_cast at hq ⊢
          have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
          rw [h2coe] at hq ⊢
          linear_combination hq
        exact hNoZero _ (hv_nz5 c3) h0_ev
      · -- `d₂ = 1 + 2 * kd₂` is ODD (`cz = 8 * d₂`):
        -- First `s` must be ODD (`s = 1 + 2 * ks`), else `u + w` has level `3`!
        obtain ⟨ks, hs_odd⟩ : ∃ ks : ℤ_[2], s = 1 + 2 * ks := by
          rcases dyadic_int_even_or_odd s with ⟨s', hs_ev⟩ | ⟨ks, hs_odd⟩
          · exfalso
            obtain ⟨h_in, h_ev⟩ := heval_pair_int 1 1 (Or.inl one_ne_zero)
            apply hNo3 ⟨_, 1 + 2 * (s' + kd₂), h_in,
              (dyadic_unit_iff_odd _).mpr ⟨s' + kd₂, rfl⟩,
              h_ev.trans (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by
                linear_combination 2 * huw_4s + 8 * hs_ev + hcz2 + 2 * hd_ev + 4 * hd₁_ev +
                  8 * hd₂_odd))⟩
          · exact ⟨ks, hs_odd⟩
        -- Now `u_w - u_u = 2 * t` where `t = 1 + 2 * kt` is ODD!
        let kt : ℤ_[2] := s - ku - 1
        let t : ℤ_[2] := 1 + 2 * kt
        have hdiff_uw : u_w - u_u = 2 * t := by
          dsimp [t, kt]
          linear_combination huw_4s - 2 * hku
        have hcz8 : cz = 8 * d₂ := by linear_combination hcz2 + 2 * hd_ev + 4 * hd₁_ev
        -- One of `ε ∈ {1, -1}` satisfies `5 * t + 3 * ε * d₂ = 2 * u_d` with `‖u_d‖ = 1`!
        obtain ⟨ε, hε_cases, u_d, hu_d, h53_eq⟩ :
            ∃ (ε : ℤ_[2]), (ε = 1 ∨ ε = -1) ∧
              ∃ u_d : ℤ_[2], ‖u_d‖ = 1 ∧ 5 * t + 3 * ε * d₂ = 2 * u_d := by
          rcases dyadic_int_even_or_odd (5 * kt + 3 * kd₂ + 4) with ⟨r, hr⟩ | ⟨r, hr⟩
          · refine ⟨-1, Or.inr rfl, 1 + 2 * (r - 3 * kd₂ - 2),
              (dyadic_unit_iff_odd _).mpr ⟨r - 3 * kd₂ - 2, rfl⟩, ?_⟩
            dsimp [t]
            rw [hd₂_odd]
            linear_combination 2 * hr
          · refine ⟨1, Or.inl rfl, 1 + 2 * r, (dyadic_unit_iff_odd _).mpr ⟨r, rfl⟩, ?_⟩
            dsimp [t]
            rw [hd₂_odd]
            linear_combination 2 * hr
        have hε3 : ε ^ 3 = ε := by rcases hε_cases with rfl | rfl <;> norm_num
        have hε4 : ε ^ 4 = 1 := by rcases hε_cases with rfl | rfl <;> norm_num
        let w₀ : V := ((3 : ℤ_[2]) : ℚ_[2]) • u + (ε : ℚ_[2]) • w
        let w₁ : V := ((1 : ℤ_[2]) : ℚ_[2]) • u + ((3 * ε : ℤ_[2]) : ℚ_[2]) • w
        let q₀ : ℤ_[2] := (3 : ℤ_[2]) ^ 4 * (2 * u_u) + 3 * ε ^ 3 * cz + ε ^ 4 * (2 * u_w)
        let q₁ : ℤ_[2] := (1 : ℤ_[2]) ^ 4 * (2 * u_u) + 1 * (3 * ε) ^ 3 * cz + (3 * ε) ^ 4 * (2 * u_w)
        have h3_ne : ((3 : ℤ_[2]) : ℚ_[2]) ≠ 0 := by norm_num
        have h1_ne : ((1 : ℤ_[2]) : ℚ_[2]) ≠ 0 := by norm_num
        obtain ⟨hw₀_nz, hw₀_in, hw₀_nz3, hw₀_sp⟩ :=
          pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz
            ((3 : ℤ_[2]) : ℚ_[2]) (ε : ℚ_[2]) (Or.inl h3_ne)
        obtain ⟨hw₁_nz, hw₁_in, hw₁_nz3, hw₁_sp⟩ :=
          pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz
            ((1 : ℤ_[2]) : ℚ_[2]) ((3 * ε : ℤ_[2]) : ℚ_[2]) (Or.inl h1_ne)
        have hq₀_ev : quarticEval M w₀ = (q₀ : ℚ_[2]) := (heval_pair_int 3 ε (Or.inl h3_ne)).2
        have hq₁_ev : quarticEval M w₁ = (q₁ : ℚ_[2]) := (heval_pair_int 1 (3 * ε) (Or.inl h1_ne)).2
        have hdiff_val : q₁ - q₀ = (2 : ℤ_[2]) ^ (4 * 1 + 3) * u_d := by
          dsimp [q₀, q₁]
          have hpow : (3 * ε) ^ 3 = 27 * ε := by rw [mul_pow, hε3]; ring
          have hpow4 : (3 * ε) ^ 4 = 81 := by rw [mul_pow, hε4]; ring
          rw [hpow, hpow4, hε3, hε4, hcz8]
          linear_combination 160 * hdiff_uw + 64 * h53_eq
        -- Show `16 ∣ q₀` (`q₀ ≠ 0`), `m₀ ∈ {4, 5}`, and invoke `master_prefix_pivot_zero (k := 1)`!
        have hq₀_ne : q₀ ≠ 0 := by
          intro h0; apply hNoZero w₀ hw₀_nz; rw [hq₀_ev, h0, PadicInt.coe_zero]
        obtain ⟨m₀, u_q, hu_q, hq₀_pow⟩ := exists_dyadic_int_eq_two_pow_mul_unit hq₀_ne
        have h16_q₀ : (2 : ℤ_[2]) ^ 4 ∣ q₀ := by
          have hε_odd : ∃ kε : ℤ_[2], ε = 1 + 2 * kε := by
            rcases hε_cases with rfl | rfl
            · exact ⟨0, by ring⟩
            · exact ⟨-1, by ring⟩
          rcases hε_odd with ⟨kε, hkε⟩
          have hed : ε * d₂ = 1 + 2 * (kε + kd₂ + 2 * kε * kd₂) := by
            rw [hkε, hd₂_odd]; ring
          refine ⟨10 * u_u + ks + 3 * (kε + kd₂ + 2 * kε * kd₂) + 2, ?_⟩
          dsimp [q₀]
          rw [hε3, hε4, hcz8]
          linear_combination 2 * huw_4s + 8 * hs_odd + 24 * hed
        have hm₀_ge4 : 4 ≤ m₀ := by
          by_contra hlt4
          have hle3 : m₀ ≤ 3 := by omega
          have hnorm_le : ‖q₀‖ ≤ (1 / 16 : ℝ) := by
            have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
            rw [← hp]
            exact (padicInt_two_pow_dvd_iff_norm_le 4 q₀).mp h16_q₀
          have hnorm_eq : ‖q₀‖ = (1 / 2 : ℝ) ^ m₀ := by
            rw [hq₀_pow, norm_mul, norm_pow, dyadic_norm_two_int, hu_q, mul_one]
          have hm_cases : m₀ = 0 ∨ m₀ = 1 ∨ m₀ = 2 ∨ m₀ = 3 := by omega
          rcases hm_cases with rfl | rfl | rfl | rfl <;> (rw [hnorm_eq] at hnorm_le; norm_num at hnorm_le)
        have hhas₀ := hasNormLevel_mod_four_of_pow_eval hw₀_in m₀ hu_q (by rw [hq₀_ev, hq₀_pow])
        have hm₀_not2 : m₀ % 4 ≠ 2 := fun h2 => hNo2 (by rwa [h2] at hhas₀)
        have hm₀_not3 : m₀ % 4 ≠ 3 := fun h3 => hNo3 (by rwa [h3] at hhas₀)
        have hm₀_lt7 : m₀ < 7 := by
          by_contra hge7
          have hm₀_ge8 : 8 ≤ m₀ := by omega
          obtain ⟨ku_q, hku_q⟩ := (dyadic_unit_iff_odd u_q).mp hu_q
          obtain ⟨ku_d, hku_d⟩ := (dyadic_unit_iff_odd u_d).mp hu_d
          let u_q1 : ℤ_[2] := (2 : ℤ_[2]) ^ (m₀ - 7) * u_q + u_d
          have hu_q1 : ‖u_q1‖ = 1 := by
            apply (dyadic_unit_iff_odd u_q1).mpr
            refine ⟨(2 : ℤ_[2]) ^ (m₀ - 8) * u_q + ku_d, ?_⟩
            dsimp [u_q1]
            have hexp : m₀ - 7 = (m₀ - 8) + 1 := by omega
            rw [hexp, pow_succ, hku_d]
            ring
          have hq₁_pow : q₁ = (2 : ℤ_[2]) ^ 7 * u_q1 := by
            have hexp : m₀ = 7 + (m₀ - 7) := by omega
            have hpow_m : (2 : ℤ_[2]) ^ m₀ = (2 : ℤ_[2]) ^ (7 + (m₀ - 7)) := congr_arg _ hexp
            have hq₀' : q₀ = (2 : ℤ_[2]) ^ 7 * ((2 : ℤ_[2]) ^ (m₀ - 7) * u_q) := by
              rw [hq₀_pow, hpow_m, pow_add, mul_assoc]
            dsimp [u_q1]
            linear_combination hdiff_val + hq₀'
          have hhas₁ := hasNormLevel_mod_four_of_pow_eval hw₁_in 7 hu_q1 (by rw [hq₁_ev, hq₁_pow])
          exact hNo3 hhas₁
        let l₀ : ℕ := m₀ - 4
        have hl₀_lt : l₀ < 3 := by dsimp [l₀]; omega
        have hm₀_eq : m₀ = 4 * 1 + l₀ := by dsimp [l₀]; omega
        rw [hm₀_eq] at hq₀_pow
        have hsplit₀ : ∀ c : Fin 3 → ℚ_[2],
            quarticEval M ((∑ i : Fin 3, c i • B.vec i) + w₀) =
              (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M w₀ :=
          fun c => (base_split_and_nz B (inCQLSubspace_mono hQ hL hw₀_in)
            (hNoZero w₀ hw₀_nz) c).2
        have hsplit₁ : ∀ c : Fin 3 → ℚ_[2],
            quarticEval M ((∑ i : Fin 3, c i • B.vec i) + w₁) =
              (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M w₁ :=
          fun c => (base_split_and_nz B (inCQLSubspace_mono hQ hL hw₁_in)
            (hNoZero w₁ hw₁_nz) c).2
        obtain ⟨x, hx0, hfx⟩ := master_prefix_pivot_zero M
          (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) he₀ he₁ he₂
          hsplit₀ hsplit₁ hw₀_nz3 hw₁_nz3 1 l₀ hl₀_lt hu_q hu_d hq₀_ev hq₁_ev hq₀_pow hdiff_val
        exact hNoZero x hx0 hfx
    · -- `d₁ = 1 + 2 * kd₁` is ODD (`cz = 4 * d₁`): VACUOUSLY IMPOSSIBLE by forbidden levels `2` and `3`!
      rcases dyadic_int_even_or_odd (ku + kw + 1) with ⟨s, hs_ev⟩ | ⟨ks, hs_odd⟩
      · -- `u_u + u_w = 4 * s`: `u + w` has `F(u + w) = 4 * (2 * s + d₁)` -> level `2`!
        obtain ⟨h_in, h_ev⟩ := heval_pair_int 1 1 (Or.inl one_ne_zero)
        have huw4 : u_u + u_w = 4 * s := by rw [hku, hkw]; linear_combination 2 * hs_ev
        apply hNo2 ⟨_, 1 + 2 * (s + kd₁), h_in,
          (dyadic_unit_iff_odd _).mpr ⟨s + kd₁, rfl⟩,
          h_ev.trans (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by
            linear_combination 2 * huw4 + hcz2 + 2 * hd_ev + 4 * hd₁_odd))⟩
      · -- `u_u + u_w = 2 * (1 + 2 * ks)`: one of `u ± w` has `F = 8 * odd` -> level `3`!
        have huw2 : u_u + u_w = 2 * (1 + 2 * ks) := by
          rw [hku, hkw]; linear_combination 2 * hs_odd
        rcases dyadic_int_even_or_odd (ks + kd₁ + 1) with ⟨r, hr_ev⟩ | ⟨r, hr_odd⟩
        · obtain ⟨h_in, h_ev⟩ := heval_pair_int 1 (-1) (Or.inl one_ne_zero)
          apply hNo3 ⟨_, 1 + 2 * (r - kd₁ - 1), h_in,
            (dyadic_unit_iff_odd _).mpr ⟨r - kd₁ - 1, rfl⟩,
            h_ev.trans (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by
              linear_combination 2 * huw2 - hcz2 - 2 * hd_ev - 4 * hd₁_odd + 8 * hr_ev))⟩
        · obtain ⟨h_in, h_ev⟩ := heval_pair_int 1 1 (Or.inl one_ne_zero)
          apply hNo3 ⟨_, 1 + 2 * r, h_in,
            (dyadic_unit_iff_odd _).mpr ⟨r, rfl⟩,
            h_ev.trans (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by
              linear_combination 2 * huw2 + hcz2 + 2 * hd_ev + 4 * hd₁_odd + 8 * hr_odd))⟩
  · -- `d = 1 + 2 * kd` is ODD (`cz = 2 * d`): classical Hensel on `1 • B.vec 1 + X • u + 1 • w` at `X = 1`!
    obtain ⟨k₁, hk₁⟩ := (dyadic_unit_iff_odd (B.unit 1)).mp (B.unit_norm 1)
    obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u_u 0 0 d (B.unit 1 + u_w) 1 (by
      left
      have hval_ev : (2 : ℤ_[2]) ^ 1 ∣
          (u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (B.unit 1 + u_w)) :=
        ⟨ku + kd + k₁ + kw + 2, by rw [hku, hd_odd, hk₁, hkw]; ring⟩
      have hval_le : ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (B.unit 1 + u_w)‖ ≤
          (1 / 2 : ℝ) := by
        simpa using (padicInt_two_pow_dvd_iff_norm_le 1 _).mp hval_ev
      have hder_unit : ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + d‖ = 1 :=
        (dyadic_unit_iff_odd _).mpr ⟨2 * u_u + kd, by rw [hd_odd]; ring⟩
      calc ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (B.unit 1 + u_w)‖
          ≤ 1 / 2 := hval_le
        _ < ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + d‖ ^ 2 := by
            rw [hder_unit]; norm_num)
    obtain ⟨_, _, hv_nz3, hv_split⟩ :=
      pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
    let c3 : Fin 3 → ℚ_[2] := ![0, 1, 0]
    have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
        ((z : ℚ_[2]) • u + (1 : ℚ_[2]) • w)) = 0 := by
      rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev_u, hev_w, hcz_eq]
      change ((0 : ℚ_[2]) ^ 4 * (B.unit 0 : ℚ_[2]) +
          (1 : ℚ_[2]) ^ 4 * ((2 * B.unit 1 : ℤ_[2]) : ℚ_[2]) +
          (0 : ℚ_[2]) ^ 4 * ((4 * B.unit 2 : ℤ_[2]) : ℚ_[2])) +
        ((z : ℚ_[2]) ^ 4 * (((2 : ℤ_[2]) ^ 1 * u_u : ℤ_[2]) : ℚ_[2]) +
          (z : ℚ_[2]) * (1 : ℚ_[2]) ^ 3 * (cz : ℚ_[2]) +
          (1 : ℚ_[2]) ^ 4 * (((2 : ℤ_[2]) ^ 1 * u_w : ℤ_[2]) : ℚ_[2])) = 0
      have hz2 : 2 * B.unit 1 + (z ^ 4 * ((2 : ℤ_[2]) ^ 1 * u_u) + z * cz +
          (2 : ℤ_[2]) ^ 1 * u_w) = 0 := by
        rw [hcz2]
        have hzz : u_u * z ^ 4 + d * z + (B.unit 1 + u_w) = 0 := by linear_combination hz
        linear_combination 2 * hzz
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz2
      rw [PadicInt.coe_zero] at hq
      push_cast at hq ⊢
      have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [h2coe] at hq ⊢
      linear_combination hq
    exact hNoZero _ (hv_nz3 c3) h0_ev

/-- **Stage 2A — `Case L2`**:
if `u ∈ S(C, Q, L)` and `w ∈ S(C, extQuad u, extLin u)` both have normalized level `2`, and
`S(C, Q, L)` has no vectors of normalized level `3`, we contradict `hNoZero`. -/
lemma resolve_pair_level2 {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {Q : List (PolarizedQuadForm ℚ_[2] V)}
    {L : List (V →ₗ[ℚ_[2]] ℚ_[2])}
    (hQ : ∀ q ∈ sortedQuadList M B.vec, q ∈ Q)
    (hL : ∀ φ ∈ sortedLinList M B.vec, φ ∈ L)
    (hNo3 : ¬ HasNormLevel M (fun i => quarticCubic M (B.vec i)) Q L 3)
    {u w : V} {u_u u_w : ℤ_[2]} (hu_u : ‖u_u‖ = 1) (hu_w : ‖u_w‖ = 1)
    (hu : InCQLSubspace (fun i => quarticCubic M (B.vec i)) Q L u)
    (hw : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) Q u)
      (extLin M (fun i => quarticCubic M (B.vec i)) Q L u) w)
    (hev_u : quarticEval M u = (((2 : ℤ_[2]) ^ 2 * u_u : ℤ_[2]) : ℚ_[2]))
    (hev_w : quarticEval M w = (((2 : ℤ_[2]) ^ 2 * u_w : ℤ_[2]) : ℚ_[2])) :
    False := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  obtain ⟨hlin_uw, hquad_uw, _⟩ :=
    inCQLSubspace_comb M (fun i => quarticCubic M (B.vec i)) Q L hu hw
  have hu_nz : quarticEval M u ≠ 0 := by
    rw [hev_u]
    intro h0
    have hz : ((2 : ℤ_[2]) ^ 2 * u_u : ℤ_[2]) = 0 := Subtype.ext h0
    have hn : ‖((2 : ℤ_[2]) ^ 2 * u_u : ℤ_[2])‖ = (1 / 4 : ℝ) := by
      rw [norm_mul, norm_pow, dyadic_norm_two_int, hu_u]; norm_num
    rw [hz, norm_zero] at hn; norm_num at hn
  have hw_nz : quarticEval M w ≠ 0 := by
    rw [hev_w]
    intro h0
    have hz : ((2 : ℤ_[2]) ^ 2 * u_w : ℤ_[2]) = 0 := Subtype.ext h0
    have hn : ‖((2 : ℤ_[2]) ^ 2 * u_w : ℤ_[2])‖ = (1 / 4 : ℝ) := by
      rw [norm_mul, norm_pow, dyadic_norm_two_int, hu_w]; norm_num
    rw [hz, norm_zero] at hn; norm_num at hn
  obtain ⟨cz, hcz_eq, hcz_dvd4⟩ :=
    pairwise_cubic_val_dvd M hNoZero (by decide) (by decide) hu_u hu_w hev_u hev_w hlin_uw hquad_uw
  have hdiv2 : ((2 + 3 * 2 + 1) / 4 : ℕ) = 2 := by decide
  rw [hdiv2] at hcz_dvd4
  rcases hcz_dvd4 with ⟨d, hcz4⟩
  obtain ⟨ku, hku⟩ := (dyadic_unit_iff_odd u_u).mp hu_u
  obtain ⟨kw, hkw⟩ := (dyadic_unit_iff_odd u_w).mp hu_w
  have heval_pair_int : ∀ (y z : ℤ_[2]), ((y : ℚ_[2]) ≠ 0 ∨ (z : ℚ_[2]) ≠ 0) →
      InCQLSubspace (fun i => quarticCubic M (B.vec i)) Q L ((y : ℚ_[2]) • u + (z : ℚ_[2]) • w) ∧
      quarticEval M ((y : ℚ_[2]) • u + (z : ℚ_[2]) • w) =
        (((y ^ 4 * (4 * u_u) + y * z ^ 3 * cz + z ^ 4 * (4 * u_w) : ℤ_[2]) : ℚ_[2])) := by
    intro y z hyz
    obtain ⟨_, h_in, _, h_sp⟩ :=
      pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz (y : ℚ_[2]) (z : ℚ_[2]) hyz
    refine ⟨h_in, ?_⟩
    have hs := h_sp 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      zero_pow (by decide : 4 ≠ 0), zero_mul] at hs
    rw [hs, hev_u, hev_w, hcz_eq]
    push_cast
    have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    have h4coe : ((4 : ℤ_[2]) : ℚ_[2]) = 4 := by norm_cast
    rw [h2coe, h4coe]
    ring
  rcases dyadic_int_even_or_odd d with ⟨d₁, hd_ev⟩ | ⟨kd, hd_odd⟩
  · rcases dyadic_int_even_or_odd d₁ with ⟨d₂, hd₁_ev⟩ | ⟨kd₁, hd₁_odd⟩
    · -- `cz = 16 * d₂` (`v₂(cz) ≥ 4`):
      -- First `u_u + u_w = 4 * s` (else `u + w` has level `3`!):
      obtain ⟨s, huw_4s⟩ : ∃ s : ℤ_[2], u_u + u_w = 4 * s := by
        rcases dyadic_int_even_or_odd (ku + kw + 1) with ⟨s, hs⟩ | ⟨ks, hs_odd⟩
        · exact ⟨s, by rw [hku, hkw]; linear_combination 2 * hs⟩
        · exfalso
          obtain ⟨h_in, h_ev⟩ := heval_pair_int 1 1 (Or.inl one_ne_zero)
          have huw2 : u_u + u_w = 2 * (1 + 2 * ks) := by
            rw [hku, hkw]; linear_combination 2 * hs_odd
          apply hNo3 ⟨_, 1 + 2 * (ks + d₂), h_in,
            (dyadic_unit_iff_odd _).mpr ⟨ks + d₂, rfl⟩,
            h_ev.trans (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by
              linear_combination 4 * huw2 + hcz4 + 4 * hd_ev + 8 * hd₁_ev))⟩
      -- Hence `{u_u mod 4, u_w mod 4} = {1, 3}`, so one of `v ∈ {u, w}` has `B.unit 2 + u_v = 4 * r₀`!
      obtain ⟨k₀, hk₀⟩ := (dyadic_unit_iff_odd (B.unit 0)).mp (B.unit_norm 0)
      obtain ⟨k₁, hk₁⟩ := (dyadic_unit_iff_odd (B.unit 1)).mp (B.unit_norm 1)
      obtain ⟨k₂, hk₂⟩ := (dyadic_unit_iff_odd (B.unit 2)).mp (B.unit_norm 2)
      obtain ⟨y_sel, z_sel, hyz_sel, u_v, hu_v, hv_ev_sel, r₀, hr₀⟩ :
          ∃ (y_sel z_sel : ℤ_[2]), ((y_sel : ℚ_[2]) ≠ 0 ∨ (z_sel : ℚ_[2]) ≠ 0) ∧
            ∃ (u_v : ℤ_[2]), ‖u_v‖ = 1 ∧
              quarticEval M ((y_sel : ℚ_[2]) • u + (z_sel : ℚ_[2]) • w) =
                (((4 * u_v : ℤ_[2]) : ℚ_[2])) ∧
              ∃ r₀ : ℤ_[2], B.unit 2 + u_v = 4 * r₀ := by
        rcases dyadic_int_even_or_odd (k₂ + ku + 1) with ⟨r₀, hr₀⟩ | ⟨r_odd, hr_odd⟩
        · refine ⟨1, 0, Or.inl one_ne_zero, u_u, hu_u, ?_, r₀,
            by rw [hk₂, hku]; linear_combination 2 * hr₀⟩
          exact ((heval_pair_int 1 0 (Or.inl one_ne_zero)).2).trans
            (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by ring))
        · refine ⟨0, 1, Or.inr one_ne_zero, u_w, hu_w, ?_, s + r_odd - ku, ?_⟩
          · exact ((heval_pair_int 0 1 (Or.inr one_ne_zero)).2).trans
              (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by ring))
          · linear_combination huw_4s + hk₂ - hku + 2 * hr_odd
      -- Lift `(a₀, a₁) = (2 * b₀, 2 * b₁)` so `4 * u₀ * b₀^4 + 8 * u₁ * b₁^4 + (u₂ + u_v) = 16 * r₂`!
      obtain ⟨b₀, r₁, hr₁⟩ : ∃ b₀ r₁ : ℤ_[2], B.unit 0 * b₀ ^ 4 + r₀ = 2 * r₁ := by
        rcases dyadic_int_even_or_odd r₀ with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨0, m, by rw [hm]; ring⟩
        · exact ⟨1, k₀ + m + 1, by rw [hm, hk₀]; ring⟩
      obtain ⟨b₁, r₂, hr₂⟩ : ∃ b₁ r₂ : ℤ_[2], B.unit 1 * b₁ ^ 4 + r₁ = 2 * r₂ := by
        rcases dyadic_int_even_or_odd r₁ with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨0, m, by rw [hm]; ring⟩
        · exact ⟨1, k₁ + m + 1, by rw [hm, hk₁]; ring⟩
      -- Solve `z^4 = 1 - 16 * r₂ * (B.unit 2)⁻¹` via `exists_pow_four_eq_of_norm_sub_one_le`!
      have hu2_ne : (B.unit 2 : ℚ_[2]) ≠ 0 := by
        intro h0; have hz : B.unit 2 = 0 := Subtype.ext h0
        have hn := B.unit_norm 2; rw [hz, norm_zero] at hn; norm_num at hn
      let inv2_q : ℚ_[2] := (B.unit 2 : ℚ_[2])⁻¹
      have hinv2_norm : ‖inv2_q‖ = 1 := by
        dsimp [inv2_q]; rw [norm_inv, PadicInt.norm_coe, B.unit_norm 2, inv_one]
      let u2_inv : ℤ_[2] := ⟨inv2_q, le_of_eq hinv2_norm⟩
      have hu2_mul : B.unit 2 * u2_inv = 1 :=
        Subtype.ext (mul_inv_cancel₀ hu2_ne)
      let target : ℤ_[2] := 1 - 16 * r₂ * u2_inv
      have htarget_le : ‖target - 1‖ ≤ (1 / 16 : ℝ) := by
        have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (target - 1) := ⟨-(r₂ * u2_inv), by dsimp [target]; ring⟩
        have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
        rw [← hp]
        exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd
      obtain ⟨z, hz⟩ := exists_pow_four_eq_of_norm_sub_one_le target htarget_le
      obtain ⟨hv_nz, hv_in, hv_nz3, _⟩ :=
        pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz
          (y_sel : ℚ_[2]) (z_sel : ℚ_[2]) hyz_sel
      let c3 : Fin 3 → ℚ_[2] := ![((2 * b₀ : ℤ_[2]) : ℚ_[2]), ((2 * b₁ : ℤ_[2]) : ℚ_[2]), (z : ℚ_[2])]
      have hsp := (base_split_and_nz B (inCQLSubspace_mono hQ hL hv_in) (hNoZero _ hv_nz) c3).2
      have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
          ((y_sel : ℚ_[2]) • u + (z_sel : ℚ_[2]) • w)) = 0 := by
        rw [hsp, hv_ev_sel, Fin.sum_univ_three, he₀, he₁, he₂]
        change (((2 * b₀ : ℤ_[2]) : ℚ_[2]) ^ 4 * (B.unit 0 : ℚ_[2]) +
            ((2 * b₁ : ℤ_[2]) : ℚ_[2]) ^ 4 * ((2 * B.unit 1 : ℤ_[2]) : ℚ_[2]) +
            (z : ℚ_[2]) ^ 4 * ((4 * B.unit 2 : ℤ_[2]) : ℚ_[2])) +
          ((4 * u_v : ℤ_[2]) : ℚ_[2]) = 0
        have hu2_z4 : B.unit 2 * z ^ 4 = B.unit 2 - 16 * r₂ := by
          calc B.unit 2 * z ^ 4 = B.unit 2 * (1 - 16 * r₂ * u2_inv) := by rw [hz]
            _ = B.unit 2 - 16 * r₂ * (B.unit 2 * u2_inv) := by ring
            _ = B.unit 2 - 16 * r₂ := by rw [hu2_mul]; ring
        have htot_z : (2 * b₀) ^ 4 * B.unit 0 + (2 * b₁) ^ 4 * (2 * B.unit 1) +
            z ^ 4 * (4 * B.unit 2) + 4 * u_v = 0 := by
          linear_combination 4 * hu2_z4 + 4 * hr₀ + 16 * hr₁ + 32 * hr₂
        have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) htot_z
        rw [PadicInt.coe_zero] at hq
        push_cast at hq ⊢
        linear_combination hq
      exact hNoZero _ (hv_nz3 c3) h0_ev
    · -- `d₁ = 1 + 2 * kd₁` is ODD (`cz = 8 * d₁`):
      -- First `u_u + u_w = 2 * s` with `‖s‖ = 1` (if `u_u + u_w = 4 * s`, `u + w` has level `3`!):
      obtain ⟨ks, huw_2s⟩ : ∃ ks : ℤ_[2], u_u + u_w = 2 * (1 + 2 * ks) := by
        rcases dyadic_int_even_or_odd (ku + kw + 1) with ⟨s, hs_ev⟩ | ⟨ks, hs_odd⟩
        · exfalso
          obtain ⟨h_in, h_ev⟩ := heval_pair_int 1 1 (Or.inl one_ne_zero)
          have huw4 : u_u + u_w = 4 * s := by rw [hku, hkw]; linear_combination 2 * hs_ev
          apply hNo3 ⟨_, 1 + 2 * (s + kd₁), h_in,
            (dyadic_unit_iff_odd _).mpr ⟨s + kd₁, rfl⟩,
            h_ev.trans (congr_arg (fun z : ℤ_[2] => (z : ℚ_[2])) (by
              linear_combination 4 * huw4 + hcz4 + 4 * hd_ev + 8 * hd₁_odd))⟩
        · exact ⟨ks, by rw [hku, hkw]; linear_combination 2 * hs_odd⟩
      -- One of `ε ∈ {1, -1}` gives `4 ∣ ((1 + 2 * ks) + ε * d₁)` -> classical Hensel!
      obtain ⟨ε, hε_cases, m_ev, hm_eq⟩ :
          ∃ ε : ℤ_[2], (ε = 1 ∨ ε = -1) ∧ ∃ m_ev : ℤ_[2], (1 + 2 * ks) + ε * d₁ = 4 * m_ev := by
        rcases dyadic_int_even_or_odd (ks + kd₁ + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · refine ⟨1, Or.inl rfl, r, ?_⟩
          rw [hd₁_odd]; linear_combination 2 * hr
        · refine ⟨-1, Or.inr rfl, r - kd₁, ?_⟩
          rw [hd₁_odd]; linear_combination 2 * hr
      have hε3 : ε ^ 3 = ε := by rcases hε_cases with rfl | rfl <;> norm_num
      have hε4 : ε ^ 4 = 1 := by rcases hε_cases with rfl | rfl <;> norm_num
      have hd₁_norm : ‖d₁‖ = 1 := (dyadic_unit_iff_odd _).mpr ⟨kd₁, hd₁_odd⟩
      have hε_unit : ‖ε‖ = 1 := by rcases hε_cases with rfl | rfl <;> simp
      obtain ⟨k_ed, hk_ed⟩ := (dyadic_unit_iff_odd (ε * d₁)).mp (by
        rw [norm_mul, hε_unit, hd₁_norm, mul_one])
      obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u_u 0 0 (2 * ε * d₁) u_w 1 (by
        left
        have hval8 : u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * ε * d₁) * 1 + u_w = 8 * m_ev := by
          linear_combination huw_2s + 2 * hm_eq
        have hval_le : ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * ε * d₁) * 1 + u_w‖ ≤
            (1 / 8 : ℝ) := by
          rw [hval8]
          have hdvd : (2 : ℤ_[2]) ^ 3 ∣ (8 * m_ev) := ⟨m_ev, by ring⟩
          have hp : ((1 / 2 : ℝ) ^ 3) = (1 / 8 : ℝ) := by norm_num
          rw [← hp]
          exact (padicInt_two_pow_dvd_iff_norm_le 3 _).mp hdvd
        have hder_eq : 4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 2 * ε * d₁ =
            (2 : ℤ_[2]) * (1 + 2 * (u_u + k_ed)) := by
          linear_combination 2 * hk_ed
        have hu_d : ‖(1 + 2 * (u_u + k_ed) : ℤ_[2])‖ = 1 :=
          (dyadic_unit_iff_odd _).mpr ⟨u_u + k_ed, rfl⟩
        have hder_norm : ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 2 * ε * d₁‖ =
            (1 / 2 : ℝ) := by
          rw [hder_eq, norm_mul, dyadic_norm_two_int, hu_d]; norm_num
        calc ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * ε * d₁) * 1 + u_w‖
            ≤ 1 / 8 := hval_le
          _ < ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 2 * ε * d₁‖ ^ 2 := by
              rw [hder_norm]; norm_num)
      have hε_ne : (ε : ℚ_[2]) ≠ 0 := by rcases hε_cases with rfl | rfl <;> norm_num
      obtain ⟨hv_nz, _⟩ :=
        pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz
          (z : ℚ_[2]) (ε : ℚ_[2]) (Or.inr hε_ne)
      have h_ev := (heval_pair_int z ε (Or.inr hε_ne)).2
      have h0_ev : quarticEval M ((z : ℚ_[2]) • u + (ε : ℚ_[2]) • w) = 0 := by
        rw [h_ev]
        have hz4 : z ^ 4 * (4 * u_u) + z * ε ^ 3 * cz + ε ^ 4 * (4 * u_w) = 0 := by
          rw [hε3, hε4, hcz4, hd_ev]
          have hzz : u_u * z ^ 4 + 2 * ε * d₁ * z + u_w = 0 := by linear_combination hz
          linear_combination 4 * hzz
        rw [hz4, PadicInt.coe_zero]
      exact hNoZero _ hv_nz h0_ev
  · -- `d = 1 + 2 * kd` is ODD (`cz = 4 * d`): classical Hensel on `1 • B.vec 2 + X • u + 1 • w` at `X = 1`!
    obtain ⟨k₂, hk₂⟩ := (dyadic_unit_iff_odd (B.unit 2)).mp (B.unit_norm 2)
    obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u_u 0 0 d (B.unit 2 + u_w) 1 (by
      left
      have hval_ev : (2 : ℤ_[2]) ^ 1 ∣
          (u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (B.unit 2 + u_w)) :=
        ⟨ku + kd + k₂ + kw + 2, by rw [hku, hd_odd, hk₂, hkw]; ring⟩
      have hval_le : ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (B.unit 2 + u_w)‖ ≤
          (1 / 2 : ℝ) := by
        simpa using (padicInt_two_pow_dvd_iff_norm_le 1 _).mp hval_ev
      have hder_unit : ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + d‖ = 1 :=
        (dyadic_unit_iff_odd _).mpr ⟨2 * u_u + kd, by rw [hd_odd]; ring⟩
      calc ‖u_u * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + d * 1 + (B.unit 2 + u_w)‖
          ≤ 1 / 2 := hval_le
        _ < ‖4 * u_u * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + d‖ ^ 2 := by
            rw [hder_unit]; norm_num)
    obtain ⟨_, _, hv_nz3, hv_split⟩ :=
      pair_comb_split_and_nz hNoZero B hQ hL hu hw hu_nz hw_nz (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
    let c3 : Fin 3 → ℚ_[2] := ![0, 0, 1]
    have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
        ((z : ℚ_[2]) • u + (1 : ℚ_[2]) • w)) = 0 := by
      rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev_u, hev_w, hcz_eq]
      change ((0 : ℚ_[2]) ^ 4 * (B.unit 0 : ℚ_[2]) +
          (0 : ℚ_[2]) ^ 4 * ((2 * B.unit 1 : ℤ_[2]) : ℚ_[2]) +
          (1 : ℚ_[2]) ^ 4 * ((4 * B.unit 2 : ℤ_[2]) : ℚ_[2])) +
        ((z : ℚ_[2]) ^ 4 * (((2 : ℤ_[2]) ^ 2 * u_u : ℤ_[2]) : ℚ_[2]) +
          (z : ℚ_[2]) * (1 : ℚ_[2]) ^ 3 * (cz : ℚ_[2]) +
          (1 : ℚ_[2]) ^ 4 * (((2 : ℤ_[2]) ^ 2 * u_w : ℤ_[2]) : ℚ_[2])) = 0
      have hz4 : 4 * B.unit 2 + (z ^ 4 * ((2 : ℤ_[2]) ^ 2 * u_u) + z * cz +
          (2 : ℤ_[2]) ^ 2 * u_w) = 0 := by
        rw [hcz4]
        have hzz : u_u * z ^ 4 + d * z + (B.unit 2 + u_w) = 0 := by linear_combination hz
        linear_combination 4 * hzz
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz4
      rw [PadicInt.coe_zero] at hq
      push_cast at hq ⊢
      have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [h2coe] at hq ⊢
      linear_combination hq
    exact hNoZero _ (hv_nz3 c3) h0_ev

/-- **Stage 2A Main Reduction Theorem**:
under `2653 < n` and `hNoZero`, any normalized completely orthogonal triple `B` of levels `(0, 1, 2)`
extends to a normalized completely orthogonal quadruple `T₄` of exact levels `(0, 1, 2, 3)`! -/
theorem exists_tuple_0123_of_base012 {n : ℕ} (hn : 2653 < n)
    {M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2])}
    (hNoZero : ∀ x : Fin n → ℚ_[2], x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2) :
    ∃ T₄ : NormOrthTuple M 4,
      T₄.lvl 0 = 0 ∧ T₄.lvl 1 = 1 ∧ T₄.lvl 2 = 2 ∧ T₄.lvl 3 = 3 := by
  let V := Fin n → ℚ_[2]
  let C : Fin 3 → TrilinearForm ℚ_[2] V := fun i => quarticCubic M (B.vec i)
  let Q₃ := sortedQuadList M B.vec
  let L₃ := sortedLinList M B.vec
  have hlen₃ : Q₃.length = 6 ∧ L₃.length = 10 := by
    rw [sortedQuadList_length, sortedLinList_length]; decide
  by_cases hHas3 : HasNormLevel M C Q₃ L₃ 3
  · -- A level-3 vector `v` exists in `(Q₃, L₃)`: adjoin `v` to `B` via `Fin.snoc`!
    rcases hHas3 with ⟨v, u_v, hv, hu_v, hev_v⟩
    obtain ⟨hvC, hvQ, hvL⟩ := inCQLSubspace_base_orth M B.vec hv
    let e4 : Fin 4 → V := Fin.snoc B.vec v
    let l4 : Fin 4 → ℕ := Fin.snoc B.lvl 3
    let u4 : Fin 4 → ℤ_[2] := Fin.snoc B.unit u_v
    have he4_lt : ∀ (idx : Fin 4) (h : idx.1 < 3), e4 idx = B.vec ⟨idx.1, h⟩ := by
      intro idx h
      have heq : idx = Fin.castSucc ⟨idx.1, h⟩ := Fin.ext rfl
      exact (congr_arg e4 heq).trans (Fin.snoc_castSucc _ _ ⟨idx.1, h⟩)
    have he4_last : ∀ (idx : Fin 4), idx.1 = 3 → e4 idx = v := by
      intro idx h
      have heq : idx = Fin.last 3 := Fin.ext h
      exact (congr_arg e4 heq).trans (Fin.snoc_last _ _)
    have horth4 : IsCompletelyOrthogonal M e4 :=
      { cub := fun i j hij => by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj | hj
          · have hi : i.1 < 3 := lt_trans hij hj
            rw [he4_lt i hi, he4_lt j hj]
            exact B.orth.cub ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
          · have hi : i.1 < 3 := by omega
            rw [he4_lt i hi, he4_last j hj]
            exact hvC ⟨i.1, hi⟩
        quad := fun i j m hij hjm => by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ m.2) with hm | hm
          · have hj : j.1 < 3 := lt_trans hjm hm
            have hi : i.1 < 3 := lt_of_le_of_lt hij hj
            rw [he4_lt i hi, he4_lt j hj, he4_lt m hm]
            exact B.orth.quad ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨m.1, hm⟩ hij hjm
          · have hj : j.1 < 3 := by omega
            have hi : i.1 < 3 := lt_of_le_of_lt hij hj
            rw [he4_lt i hi, he4_lt j hj, he4_last m hm]
            exact hvQ ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
        lin := fun i j m t hij hjm hmt => by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ t.2) with ht | ht
          · have hm : m.1 < 3 := lt_trans hmt ht
            have hj : j.1 < 3 := lt_of_le_of_lt hjm hm
            have hi : i.1 < 3 := lt_of_le_of_lt hij hj
            rw [he4_lt i hi, he4_lt j hj, he4_lt m hm, he4_lt t ht]
            exact B.orth.lin ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨m.1, hm⟩ ⟨t.1, ht⟩ hij hjm hmt
          · have hm : m.1 < 3 := by omega
            have hj : j.1 < 3 := lt_of_le_of_lt hjm hm
            have hi : i.1 < 3 := lt_of_le_of_lt hij hj
            rw [he4_lt i hi, he4_lt j hj, he4_lt m hm, he4_last t ht]
            exact hvL ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨m.1, hm⟩ hij hjm }
    have h0_eq : (0 : Fin 4) = Fin.castSucc (0 : Fin 3) := Fin.ext rfl
    have h1_eq : (1 : Fin 4) = Fin.castSucc (1 : Fin 3) := Fin.ext rfl
    have h2_eq : (2 : Fin 4) = Fin.castSucc (2 : Fin 3) := Fin.ext rfl
    have h3_eq : (3 : Fin 4) = Fin.last 3 := Fin.ext rfl
    refine ⟨
      { vec := e4
        lvl := l4
        unit := u4
        lvl_lt := fun i => by
          refine Fin.lastCases ?_ ?_ i
          · dsimp only [l4]; rw [Fin.snoc_last]; decide
          · intro j; dsimp only [l4]; rw [Fin.snoc_castSucc]; exact B.lvl_lt j
        unit_norm := fun i => by
          refine Fin.lastCases ?_ ?_ i
          · dsimp only [u4]; rw [Fin.snoc_last]; exact hu_v
          · intro j; dsimp only [u4]; rw [Fin.snoc_castSucc]; exact B.unit_norm j
        eval_eq := fun i => by
          refine Fin.lastCases ?_ ?_ i
          · dsimp only [e4, l4, u4]; rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]; exact hev_v
          · intro j
            dsimp only [e4, l4, u4]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact B.eval_eq j
        orth := horth4 },
      (congr_arg l4 h0_eq).trans ((Fin.snoc_castSucc _ _ 0).trans hB0),
      (congr_arg l4 h1_eq).trans ((Fin.snoc_castSucc _ _ 1).trans hB1),
      (congr_arg l4 h2_eq).trans ((Fin.snoc_castSucc _ _ 2).trans hB2),
      (congr_arg l4 h3_eq).trans (Fin.snoc_last _ _)⟩
  · -- No level-3 vector exists in `(Q₃, L₃)`: run the 3-step `L2 -> L1 -> L0` cascade!
    exfalso
    -- Step A: obtain `(Qa, La)` containing `(Q₃, L₃)` with lengths `(6, 10)` or `(10, 20)` and no level `2` or `3`:
    obtain ⟨Qa, La, hQa, hLa, hlen_a, hNo3_a, hNo2_a⟩ :
        ∃ Qa La, (∀ q ∈ Q₃, q ∈ Qa) ∧ (∀ φ ∈ L₃, φ ∈ La) ∧
          ((Qa.length = 6 ∧ La.length = 10) ∨ (Qa.length = 10 ∧ La.length = 20)) ∧
          ¬ HasNormLevel M C Qa La 3 ∧ ¬ HasNormLevel M C Qa La 2 := by
      by_cases hHas2_3 : HasNormLevel M C Q₃ L₃ 2
      · rcases hHas2_3 with ⟨u₃, uu₃, hu₃, huu₃, hev_u₃⟩
        let Q₄ := extQuad M C Q₃ u₃
        let L₄ := extLin M C Q₃ L₃ u₃
        have hQ₃₄ := sub_extQuad M C Q₃ u₃
        have hL₃₄ := sub_extLin M C Q₃ L₃ u₃
        by_cases hHas2_4 : HasNormLevel M C Q₄ L₄ 2
        · rcases hHas2_4 with ⟨w₄, uw₄, hw₄, huw₄, hev_w₄⟩
          exact False.elim (resolve_pair_level2 hNoZero B hB0 hB1 hB2
            (fun _ h => h) (fun _ h => h) hHas3 huu₃ huw₄ hu₃ hw₄ hev_u₃ hev_w₄)
        · refine ⟨Q₄, L₄, hQ₃₄, hL₃₄, Or.inr ?_,
            fun h => hHas3 (hasNormLevel_mono hQ₃₄ hL₃₄ h), hHas2_4⟩
          rw [extQuad_length, extLin_length, hlen₃.1, hlen₃.2]
          exact ⟨rfl, rfl⟩
      · exact ⟨Q₃, L₃, fun _ h => h, fun _ h => h, Or.inl hlen₃, hHas3, hHas2_3⟩
    -- Step B: obtain `(Qc, Lc)` containing `(Q₃, L₃)` with lengths `(6, 10)`, `(10, 20)`, or `(14, 34)`
    -- and no level `1`, `2`, or `3`:
    obtain ⟨Qc, Lc, hQc, hLc, hlen_c, hNo3_c, hNo2_c, hNo1_c⟩ :
        ∃ Qc Lc, (∀ q ∈ Q₃, q ∈ Qc) ∧ (∀ φ ∈ L₃, φ ∈ Lc) ∧
          ((Qc.length = 6 ∧ Lc.length = 10) ∨ (Qc.length = 10 ∧ Lc.length = 20) ∨
            (Qc.length = 14 ∧ Lc.length = 34)) ∧
          ¬ HasNormLevel M C Qc Lc 3 ∧ ¬ HasNormLevel M C Qc Lc 2 ∧
          ¬ HasNormLevel M C Qc Lc 1 := by
      by_cases hHas1_a : HasNormLevel M C Qa La 1
      · rcases hHas1_a with ⟨ua, uua, hua, huua, hev_ua⟩
        let Qb := extQuad M C Qa ua
        let Lb := extLin M C Qa La ua
        have hQab := sub_extQuad M C Qa ua
        have hLab := sub_extLin M C Qa La ua
        by_cases hHas1_b : HasNormLevel M C Qb Lb 1
        · rcases hHas1_b with ⟨wb, uwb, hwb, huwb, hev_wb⟩
          exact False.elim (resolve_pair_level1 hNoZero B hB0 hB1 hB2
            hQa hLa hNo2_a hNo3_a huua huwb hua hwb hev_ua hev_wb)
        · refine ⟨Qb, Lb, fun q hq => hQab q (hQa q hq), fun φ hφ => hLab φ (hLa φ hφ), ?_,
            fun h => hNo3_a (hasNormLevel_mono hQab hLab h),
            fun h => hNo2_a (hasNormLevel_mono hQab hLab h), hHas1_b⟩
          rcases hlen_a with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; left; rw [extQuad_length, extLin_length, h1, h2]; exact ⟨rfl, rfl⟩
          · right; right; rw [extQuad_length, extLin_length, h1, h2]; exact ⟨rfl, rfl⟩
      · refine ⟨Qa, La, hQa, hLa, ?_, hNo3_a, hNo2_a, hHas1_a⟩
        rcases hlen_a with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    -- Step C: pick `uc ∈ (Qc, Lc)` and `wd ∈ ext(Qc, Lc, uc)` (at most `(18, 52)` -> `2653 < n`!):
    have hlen_c4 : (Qc.length = 6 ∧ Lc.length = 10) ∨ (Qc.length = 10 ∧ Lc.length = 20) ∨
        (Qc.length = 14 ∧ Lc.length = 34) ∨ (Qc.length = 18 ∧ Lc.length = 52) := by
      rcases hlen_c with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    obtain ⟨uc, l_uc, uuc, _, huc_in, hluc_lt, huuc, hev_uc⟩ :=
      exists_norm_inCQLSubspace hn M hNoZero C Qc Lc hlen_c4
    have hluc0 : l_uc = 0 := by
      have hc : l_uc = 0 ∨ l_uc = 1 ∨ l_uc = 2 ∨ l_uc = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · exact h0
      · subst h1; exact False.elim (hNo1_c ⟨uc, uuc, huc_in, huuc, hev_uc⟩)
      · subst h2; exact False.elim (hNo2_c ⟨uc, uuc, huc_in, huuc, hev_uc⟩)
      · subst h3; exact False.elim (hNo3_c ⟨uc, uuc, huc_in, huuc, hev_uc⟩)
    subst hluc0
    let Qd := extQuad M C Qc uc
    let Ld := extLin M C Qc Lc uc
    have hlen_d4 : (Qd.length = 6 ∧ Ld.length = 10) ∨ (Qd.length = 10 ∧ Ld.length = 20) ∨
        (Qd.length = 14 ∧ Ld.length = 34) ∨ (Qd.length = 18 ∧ Ld.length = 52) := by
      rcases hlen_c with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; rw [extQuad_length, extLin_length, h1, h2]; exact ⟨rfl, rfl⟩
      · right; right; left; rw [extQuad_length, extLin_length, h1, h2]; exact ⟨rfl, rfl⟩
      · right; right; right; rw [extQuad_length, extLin_length, h1, h2]; exact ⟨rfl, rfl⟩
    obtain ⟨wd, l_wd, uwd, _, hwd_in, hlwd_lt, huwd, hev_wd⟩ :=
      exists_norm_inCQLSubspace hn M hNoZero C Qd Ld hlen_d4
    have hwd_c : InCQLSubspace C Qc Lc wd :=
      inCQLSubspace_mono (sub_extQuad M C Qc uc) (sub_extLin M C Qc Lc uc) hwd_in
    have hlwd0 : l_wd = 0 := by
      have hc : l_wd = 0 ∨ l_wd = 1 ∨ l_wd = 2 ∨ l_wd = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · exact h0
      · subst h1; exact False.elim (hNo1_c ⟨wd, uwd, hwd_c, huwd, hev_wd⟩)
      · subst h2; exact False.elim (hNo2_c ⟨wd, uwd, hwd_c, huwd, hev_wd⟩)
      · subst h3; exact False.elim (hNo3_c ⟨wd, uwd, hwd_c, huwd, hev_wd⟩)
    subst hlwd0
    exact resolve_pair_level0 hNoZero B hB0 hB1 hB2 hQc hLc hNo1_c hNo2_c hNo3_c
      huuc huwd huc_in hwd_in hev_uc hev_wd

end Stage2ANoLevelThree

section Stage2BFourLevels

lemma eval_pow_unit_ne_zero {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V} {v : V} {l : ℕ} {u : ℤ_[2]}
    (hu : ‖u‖ = 1)
    (hev : quarticEval M v = (((2 : ℤ_[2]) ^ l * u : ℤ_[2]) : ℚ_[2])) :
    quarticEval M v ≠ 0 := by
  intro h0
  rw [h0] at hev
  have hz : ((2 : ℤ_[2]) ^ l * u : ℤ_[2]) = 0 := Subtype.ext hev.symm
  have hn : ‖((2 : ℤ_[2]) ^ l * u : ℤ_[2])‖ = (1 / 2 : ℝ) ^ l := by
    rw [norm_mul, norm_pow, dyadic_norm_two_int, hu, mul_one]
  rw [hz, norm_zero] at hn
  have : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
  linarith

/-- **5-Vector Cross-Cubic Pinning Lemma (`l_u < 3`)**:
if `e₃` is normalized at level `3` in `S(C, Q₃, L₃)` and `u` is normalized at level `l_u < 3` in
`S(C, extQuad e₃, extLin e₃)`, then `cubicEval (quarticCubic M e₃) u = 8 * d` with `‖d‖ = 1`. -/
lemma pin_cubic_against_level3_lt {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {e₃ u : V} {l_u : ℕ} (hl_u : l_u < 3)
    {u₃ u_u : ℤ_[2]} (hu₃ : ‖u₃‖ = 1) (hu_u : ‖u_u‖ = 1)
    (he₃ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃)
    (hu : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) u)
    (hev₃ : quarticEval M e₃ = (((2 : ℤ_[2]) ^ 3 * u₃ : ℤ_[2]) : ℚ_[2]))
    (hev_u : quarticEval M u = (((2 : ℤ_[2]) ^ l_u * u_u : ℤ_[2]) : ℚ_[2])) :
    ∃ d : ℤ_[2], ‖d‖ = 1 ∧ cubicEval (quarticCubic M e₃) u = ((8 * d : ℤ_[2]) : ℚ_[2]) := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  have he₃_nz : quarticEval M e₃ ≠ 0 := eval_pow_unit_ne_zero hu₃ hev₃
  have hu_nz : quarticEval M u ≠ 0 := eval_pow_unit_ne_zero hu_u hev_u
  obtain ⟨hlin_3u, hquad_3u, _⟩ :=
    inCQLSubspace_comb M (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) he₃ hu
  obtain ⟨cz, hcz_eq, hcz_dvd⟩ :=
    pairwise_cubic_val_dvd M hNoZero (by decide) (by omega) hu₃ hu_u hev₃ hev_u hlin_3u hquad_3u
  have hdvd1 : (2 : ℤ_[2]) ^ 1 ∣ cz :=
    dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (by omega : 1 ≤ (3 + 3 * l_u + 1) / 4)) hcz_dvd
  rcases hdvd1 with ⟨c₁, hc₁⟩
  have hcz2 : cz = 2 * c₁ := by simpa using hc₁
  rcases dyadic_int_even_or_odd c₁ with ⟨c₂, hc₂⟩ | ⟨kc₁, hkc₁⟩
  · have hcz4 : cz = 4 * c₂ := by rw [hcz2, hc₂]; ring
    rcases dyadic_int_even_or_odd c₂ with ⟨d, hd⟩ | ⟨kc₂, hkc₂⟩
    · have hcz8 : cz = 8 * d := by rw [hcz4, hd]; ring
      rcases dyadic_int_even_or_odd d with ⟨d', hd'⟩ | ⟨kd, hkd⟩
      · -- `cz = 16 * d'`: `master_prefix_pivot_zero` (`k = 0, l = l_u`) on `u` vs `e₃ + u`!
        exfalso
        have hcz16 : cz = 16 * d' := by rw [hcz8, hd']; ring
        obtain ⟨k₃, hk₃⟩ := (dyadic_unit_iff_odd u₃).mp hu₃
        obtain ⟨_, _, hv_nz0, hv_split0⟩ :=
          pair_comb_split_and_nz hNoZero B (fun _ h => h) (fun _ h => h)
            he₃ hu he₃_nz hu_nz 0 1 (Or.inr one_ne_zero)
        obtain ⟨_, _, hv_nz1, hv_split1⟩ :=
          pair_comb_split_and_nz hNoZero B (fun _ h => h) (fun _ h => h)
            he₃ hu he₃_nz hu_nz 1 1 (Or.inl one_ne_zero)
        let w₀ := (0 : ℚ_[2]) • e₃ + (1 : ℚ_[2]) • u
        let w₁ := (1 : ℚ_[2]) • e₃ + (1 : ℚ_[2]) • u
        let q₀ : ℤ_[2] := (2 : ℤ_[2]) ^ l_u * u_u
        let q₁ : ℤ_[2] := 8 * u₃ + 16 * d' + (2 : ℤ_[2]) ^ l_u * u_u
        have hq₀ : quarticEval M w₀ = (q₀ : ℚ_[2]) := by
          dsimp [w₀]; rw [zero_smul, zero_add, one_smul, hev_u]
        have hq₁ : quarticEval M w₁ = (q₁ : ℚ_[2]) := by
          have hs := hv_split1 0
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
            zero_pow (by decide : 4 ≠ 0), zero_mul] at hs
          change quarticEval M w₁ = _ at hs
          rw [hs, hev₃, hev_u, hcz_eq]
          have hz : (2 : ℤ_[2]) ^ 3 * u₃ + cz + (2 : ℤ_[2]) ^ l_u * u_u = q₁ := by
            dsimp [q₁]; rw [hcz16]; ring
          have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
          push_cast at hq ⊢
          have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
          rw [h2coe] at hq ⊢
          linear_combination hq
        have hsplit₀ : ∀ c : Fin 3 → ℚ_[2],
            quarticEval M ((∑ i : Fin 3, c i • B.vec i) + w₀) =
              (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M w₀ := by
          intro c
          have hs0 := hv_split0 0
          rw [show (∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w₀ = w₀ by simp,
            show (∑ i : Fin 3, ((0 : Fin 3 → ℚ_[2]) i) ^ 4 * quarticEval M (B.vec i)) = 0 by simp,
            zero_add] at hs0
          rw [hv_split0 c, hs0]
        have hsplit₁ : ∀ c : Fin 3 → ℚ_[2],
            quarticEval M ((∑ i : Fin 3, c i • B.vec i) + w₁) =
              (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M w₁ := by
          intro c
          have hs0 := hv_split1 0
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
            zero_pow (by decide : 4 ≠ 0), zero_mul] at hs0
          change quarticEval M w₁ = _ at hs0
          rw [hv_split1 c, hs0]
        have hu_d : ‖(u₃ + 2 * d' : ℤ_[2])‖ = 1 :=
          (dyadic_unit_iff_odd _).mpr ⟨k₃ + d', by rw [hk₃]; ring⟩
        obtain ⟨x, hx_ne, hx_ev⟩ :=
          master_prefix_pivot_zero M (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2)
            he₀ he₁ he₂ hsplit₀ hsplit₁ hv_nz0 hv_nz1 0 l_u hl_u hu_u hu_d hq₀ hq₁
            (by dsimp [q₀]; simp)
            (by dsimp [q₀, q₁]; ring)
        exact hNoZero x hx_ne hx_ev
      · -- `cz = 8 * d` with `d` odd!
        exact ⟨d, (dyadic_unit_iff_odd d).mpr ⟨kd, hkd⟩, by rw [hcz_eq, hcz8]⟩
    · -- `cz = 4 * c₂` with `c₂` odd: prefix cancel `k = 0` + classical Hensel at `X = 0`!
      exfalso
      obtain ⟨a₀, a₁, a₂, r_pref, hr_pref⟩ :=
        exists_prefix_cancel (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) 0
          (S := (2 : ℤ_[2]) ^ l_u * u_u) ⟨(2 : ℤ_[2]) ^ l_u * u_u, by simp⟩
      have hu_c₂ : ‖c₂‖ = 1 := (dyadic_unit_iff_odd c₂).mpr ⟨kc₂, hkc₂⟩
      obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel (2 * u₃) 0 0 c₂ (2 * r_pref) 0 (by
        left
        have hval : (2 * u₃) * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + c₂ * 0 + 2 * r_pref =
            2 * r_pref := by ring
        have hval_le : ‖(2 * u₃) * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + c₂ * 0 + 2 * r_pref‖ ≤
            (1 / 2 : ℝ) := by
          rw [hval]
          have hdvd : (2 : ℤ_[2]) ^ 1 ∣ (2 * r_pref) := ⟨r_pref, by ring⟩
          simpa using (padicInt_two_pow_dvd_iff_norm_le 1 _).mp hdvd
        have hder : 4 * (2 * u₃) * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * 0 * 0 + c₂ = c₂ := by ring
        calc ‖(2 * u₃) * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + c₂ * 0 + 2 * r_pref‖
            ≤ 1 / 2 := hval_le
          _ < ‖4 * (2 * u₃) * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * 0 * 0 + c₂‖ ^ 2 := by
              rw [hder, hu_c₂]; norm_num)
      obtain ⟨_, _, hv_nz, hv_split⟩ :=
        pair_comb_split_and_nz hNoZero B (fun _ h => h) (fun _ h => h)
          he₃ hu he₃_nz hu_nz (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
      let c3 : Fin 3 → ℚ_[2] := ![(a₀ : ℚ_[2]), (a₁ : ℚ_[2]), (a₂ : ℚ_[2])]
      have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
          ((z : ℚ_[2]) • e₃ + (1 : ℚ_[2]) • u)) = 0 := by
        rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev₃, hev_u, hcz_eq]
        have hz4 : (a₀ ^ 4 * B.unit 0 + a₁ ^ 4 * (2 * B.unit 1) + a₂ ^ 4 * (4 * B.unit 2)) +
            (z ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + z * cz + (2 : ℤ_[2]) ^ l_u * u_u) = 0 := by
          rw [hcz4]
          have hpr : B.unit 0 * a₀ ^ 4 + 2 * B.unit 1 * a₁ ^ 4 + 4 * B.unit 2 * a₂ ^ 4 +
              (2 : ℤ_[2]) ^ l_u * u_u = 8 * r_pref := by simpa using hr_pref
          have hzz : (2 * u₃) * z ^ 4 + c₂ * z + 2 * r_pref = 0 := by linear_combination hz
          linear_combination hpr + 4 * hzz
        have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz4
        rw [PadicInt.coe_zero] at hq
        push_cast at hq ⊢
        have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
        rw [h2coe] at hq ⊢
        dsimp [c3]
        linear_combination hq
      exact hNoZero _ (hv_nz c3) h0_ev
  · -- `cz = 2 * c₁` with `c₁` odd: prefix cancel `k = 0` + classical Hensel at `X = 0`!
    exfalso
    obtain ⟨a₀, a₁, a₂, r_pref, hr_pref⟩ :=
      exists_prefix_cancel (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) 0
        (S := (2 : ℤ_[2]) ^ l_u * u_u) ⟨(2 : ℤ_[2]) ^ l_u * u_u, by simp⟩
    have hu_c₁ : ‖c₁‖ = 1 := (dyadic_unit_iff_odd c₁).mpr ⟨kc₁, hkc₁⟩
    obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel (4 * u₃) 0 0 c₁ (4 * r_pref) 0 (by
      left
      have hval : (4 * u₃) * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + c₁ * 0 + 4 * r_pref =
          4 * r_pref := by ring
      have hval_le : ‖(4 * u₃) * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + c₁ * 0 + 4 * r_pref‖ ≤
          (1 / 4 : ℝ) := by
        rw [hval]
        have hdvd : (2 : ℤ_[2]) ^ 2 ∣ (4 * r_pref) := ⟨r_pref, by ring⟩
        have hp : ((1 / 2 : ℝ) ^ 2) = (1 / 4 : ℝ) := by norm_num
        rw [← hp]
        exact (padicInt_two_pow_dvd_iff_norm_le 2 _).mp hdvd
      have hder : 4 * (4 * u₃) * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * 0 * 0 + c₁ = c₁ := by ring
      calc ‖(4 * u₃) * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + c₁ * 0 + 4 * r_pref‖
          ≤ 1 / 4 := hval_le
        _ < ‖4 * (4 * u₃) * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * 0 * 0 + c₁‖ ^ 2 := by
            rw [hder, hu_c₁]; norm_num)
    obtain ⟨_, _, hv_nz, hv_split⟩ :=
      pair_comb_split_and_nz hNoZero B (fun _ h => h) (fun _ h => h)
        he₃ hu he₃_nz hu_nz (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
    let c3 : Fin 3 → ℚ_[2] := ![(a₀ : ℚ_[2]), (a₁ : ℚ_[2]), (a₂ : ℚ_[2])]
    have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
        ((z : ℚ_[2]) • e₃ + (1 : ℚ_[2]) • u)) = 0 := by
      rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev₃, hev_u, hcz_eq]
      have hz2 : (a₀ ^ 4 * B.unit 0 + a₁ ^ 4 * (2 * B.unit 1) + a₂ ^ 4 * (4 * B.unit 2)) +
          (z ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + z * cz + (2 : ℤ_[2]) ^ l_u * u_u) = 0 := by
        rw [hcz2]
        have hpr : B.unit 0 * a₀ ^ 4 + 2 * B.unit 1 * a₁ ^ 4 + 4 * B.unit 2 * a₂ ^ 4 +
            (2 : ℤ_[2]) ^ l_u * u_u = 8 * r_pref := by simpa using hr_pref
        have hzz : (4 * u₃) * z ^ 4 + c₁ * z + 4 * r_pref = 0 := by linear_combination hz
        linear_combination hpr + 2 * hzz
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz2
      rw [PadicInt.coe_zero] at hq
      push_cast at hq ⊢
      have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [h2coe] at hq ⊢
      dsimp [c3]
      linear_combination hq
    exact hNoZero _ (hv_nz c3) h0_ev

/-- **5-Vector Cross-Cubic Pinning Lemma (`l_u = 3`)**:
if both `e₃` and `u` are normalized at level `3`, then `cubicEval (quarticCubic M e₃) u` is either
`8 * d` or `32 * d` for some dyadic unit `d` (`‖d‖ = 1`). -/
lemma pin_cubic_against_level3_eq {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {e₃ u : V} {u₃ u_u : ℤ_[2]} (hu₃ : ‖u₃‖ = 1) (hu_u : ‖u_u‖ = 1)
    (he₃ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃)
    (hu : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) u)
    (hev₃ : quarticEval M e₃ = (((2 : ℤ_[2]) ^ 3 * u₃ : ℤ_[2]) : ℚ_[2]))
    (hev_u : quarticEval M u = (((2 : ℤ_[2]) ^ 3 * u_u : ℤ_[2]) : ℚ_[2])) :
    ∃ d : ℤ_[2], ‖d‖ = 1 ∧
      (cubicEval (quarticCubic M e₃) u = ((8 * d : ℤ_[2]) : ℚ_[2]) ∨
        cubicEval (quarticCubic M e₃) u = ((32 * d : ℤ_[2]) : ℚ_[2])) := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  have he₃_nz : quarticEval M e₃ ≠ 0 := eval_pow_unit_ne_zero hu₃ hev₃
  have hu_nz : quarticEval M u ≠ 0 := eval_pow_unit_ne_zero hu_u hev_u
  obtain ⟨hlin_3u, hquad_3u, _⟩ :=
    inCQLSubspace_comb M (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) he₃ hu
  obtain ⟨cz, hcz_eq, hcz_dvd⟩ :=
    pairwise_cubic_val_dvd M hNoZero (by decide) (by decide) hu₃ hu_u hev₃ hev_u hlin_3u hquad_3u
  have hdvd3 : (2 : ℤ_[2]) ^ 3 ∣ cz := by simpa using hcz_dvd
  rcases hdvd3 with ⟨d₀, hd₀⟩
  have hcz8 : cz = 8 * d₀ := by
    have : (2 : ℤ_[2]) ^ 3 = 8 := by ring
    rw [this] at hd₀; exact hd₀
  obtain ⟨k₃, hk₃⟩ := (dyadic_unit_iff_odd u₃).mp hu₃
  obtain ⟨ku, hku⟩ := (dyadic_unit_iff_odd u_u).mp hu_u
  rcases dyadic_int_even_or_odd d₀ with ⟨d₁, hd₁⟩ | ⟨kd₀, hkd₀⟩
  · have hcz16 : cz = 16 * d₁ := by rw [hcz8, hd₁]; ring
    rcases dyadic_int_even_or_odd d₁ with ⟨d₂, hd₂⟩ | ⟨kd₁, hkd₁⟩
    · have hcz32 : cz = 32 * d₂ := by rw [hcz16, hd₂]; ring
      rcases dyadic_int_even_or_odd d₂ with ⟨d₃, hd₃⟩ | ⟨kd₂, hkd₂⟩
      · -- `cz = 64 * d₃`: prefix cancel `k = 1` + Dumke Hensel at `X = 1`!
        exfalso
        have hcz64 : cz = 64 * d₃ := by rw [hcz32, hd₃]; ring
        let S : ℤ_[2] := 8 * (u₃ + u_u) + 64 * d₃
        have hS16 : (16 : ℤ_[2]) ^ 1 ∣ S :=
          ⟨k₃ + ku + 1 + 4 * d₃, by dsimp [S]; rw [hk₃, hku]; ring⟩
        obtain ⟨a₀, a₁, a₂, r_pref, hr_pref⟩ :=
          exists_prefix_cancel (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) 1 hS16
        let c₀ : ℤ_[2] := 16 * r_pref - u₃ - 8 * d₃
        obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₃ 0 0 (8 * d₃) c₀ 1 (by
          right
          have hval : u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (8 * d₃) * 1 + c₀ =
              16 * r_pref := by dsimp [c₀]; ring
          have hval_le : ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (8 * d₃) * 1 + c₀‖ ≤
              (1 / 16 : ℝ) := by
            rw [hval]
            have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (16 * r_pref) := ⟨r_pref, by ring⟩
            have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
            rw [← hp]
            exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd
          have hder_eq : 4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 8 * d₃ =
              (2 : ℤ_[2]) ^ 2 * (1 + 2 * (k₃ + d₃)) := by rw [hk₃]; ring
          have hu_d : ‖(1 + 2 * (k₃ + d₃) : ℤ_[2])‖ = 1 :=
            (dyadic_unit_iff_odd _).mpr ⟨k₃ + d₃, rfl⟩
          have hder_norm : ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 8 * d₃‖ =
              (1 / 4 : ℝ) := by
            rw [hder_eq, norm_mul, norm_pow, dyadic_norm_two_int, hu_d]; norm_num
          refine ⟨?_, by rw [hder_norm]; norm_num, by rw [hder_norm]; norm_num,
            ⟨3 * u₃, by ring⟩⟩
          calc ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (8 * d₃) * 1 + c₀‖
              ≤ 1 / 16 := hval_le
            _ ≤ ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 8 * d₃‖ ^ 2 := by
                rw [hder_norm]; norm_num)
        obtain ⟨_, _, hv_nz, hv_split⟩ :=
          pair_comb_split_and_nz hNoZero B (fun _ h => h) (fun _ h => h)
            he₃ hu he₃_nz hu_nz (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
        let c3 : Fin 3 → ℚ_[2] := ![(a₀ : ℚ_[2]), (a₁ : ℚ_[2]), (a₂ : ℚ_[2])]
        have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
            ((z : ℚ_[2]) • e₃ + (1 : ℚ_[2]) • u)) = 0 := by
          rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev₃, hev_u, hcz_eq]
          have hz8 : (a₀ ^ 4 * B.unit 0 + a₁ ^ 4 * (2 * B.unit 1) + a₂ ^ 4 * (4 * B.unit 2)) +
              (z ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + z * cz + (2 : ℤ_[2]) ^ 3 * u_u) = 0 := by
            rw [hcz64]
            have hpr : B.unit 0 * a₀ ^ 4 + 2 * B.unit 1 * a₁ ^ 4 + 4 * B.unit 2 * a₂ ^ 4 + S =
                8 * 16 * r_pref := by simpa using hr_pref
            have hzz : u₃ * z ^ 4 + (8 * d₃) * z + c₀ = 0 := by linear_combination hz
            dsimp [S, c₀] at hpr hzz
            linear_combination hpr + 8 * hzz
          have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz8
          rw [PadicInt.coe_zero] at hq
          push_cast at hq ⊢
          have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
          rw [h2coe] at hq ⊢
          dsimp [c3]
          linear_combination hq
        exact hNoZero _ (hv_nz c3) h0_ev
      · -- `cz = 32 * d₂` with `d₂` odd!
        exact ⟨d₂, (dyadic_unit_iff_odd d₂).mpr ⟨kd₂, hkd₂⟩, Or.inr (by rw [hcz_eq, hcz32])⟩
    · -- `cz = 16 * d₁` with `d₁` odd: prefix cancel `k = 1` + classical Hensel at `X = 1`!
      exfalso
      let S : ℤ_[2] := 8 * (u₃ + u_u) + 16 * d₁
      have hS16 : (16 : ℤ_[2]) ^ 1 ∣ S :=
        ⟨k₃ + ku + 1 + d₁, by dsimp [S]; rw [hk₃, hku]; ring⟩
      obtain ⟨a₀, a₁, a₂, r_pref, hr_pref⟩ :=
        exists_prefix_cancel (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) 1 hS16
      let c₀ : ℤ_[2] := 16 * r_pref - u₃ - 2 * d₁
      obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₃ 0 0 (2 * d₁) c₀ 1 (by
        left
        have hval : u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * d₁) * 1 + c₀ =
            16 * r_pref := by dsimp [c₀]; ring
        have hval_le : ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * d₁) * 1 + c₀‖ ≤
            (1 / 16 : ℝ) := by
          rw [hval]
          have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (16 * r_pref) := ⟨r_pref, by ring⟩
          have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
          rw [← hp]
          exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd
        have hder_eq : 4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 2 * d₁ =
            (2 : ℤ_[2]) * (1 + 2 * (u₃ + kd₁)) := by rw [hkd₁]; ring
        have hu_d : ‖(1 + 2 * (u₃ + kd₁) : ℤ_[2])‖ = 1 :=
          (dyadic_unit_iff_odd _).mpr ⟨u₃ + kd₁, rfl⟩
        have hder_norm : ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 2 * d₁‖ =
            (1 / 2 : ℝ) := by
          rw [hder_eq, norm_mul, dyadic_norm_two_int, hu_d]; norm_num
        calc ‖u₃ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (2 * d₁) * 1 + c₀‖
            ≤ 1 / 16 := hval_le
          _ < ‖4 * u₃ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 2 * d₁‖ ^ 2 := by
              rw [hder_norm]; norm_num)
      obtain ⟨_, _, hv_nz, hv_split⟩ :=
        pair_comb_split_and_nz hNoZero B (fun _ h => h) (fun _ h => h)
          he₃ hu he₃_nz hu_nz (z : ℚ_[2]) 1 (Or.inr one_ne_zero)
      let c3 : Fin 3 → ℚ_[2] := ![(a₀ : ℚ_[2]), (a₁ : ℚ_[2]), (a₂ : ℚ_[2])]
      have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
          ((z : ℚ_[2]) • e₃ + (1 : ℚ_[2]) • u)) = 0 := by
        rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev₃, hev_u, hcz_eq]
        have hz8 : (a₀ ^ 4 * B.unit 0 + a₁ ^ 4 * (2 * B.unit 1) + a₂ ^ 4 * (4 * B.unit 2)) +
            (z ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + z * cz + (2 : ℤ_[2]) ^ 3 * u_u) = 0 := by
          rw [hcz16]
          have hpr : B.unit 0 * a₀ ^ 4 + 2 * B.unit 1 * a₁ ^ 4 + 4 * B.unit 2 * a₂ ^ 4 + S =
              8 * 16 * r_pref := by simpa using hr_pref
          have hzz : u₃ * z ^ 4 + (2 * d₁) * z + c₀ = 0 := by linear_combination hz
          dsimp [S, c₀] at hpr hzz
          linear_combination hpr + 8 * hzz
        have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz8
        rw [PadicInt.coe_zero] at hq
        push_cast at hq ⊢
        have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
        rw [h2coe] at hq ⊢
        dsimp [c3]
        linear_combination hq
      exact hNoZero _ (hv_nz c3) h0_ev
  · -- `cz = 8 * d₀` with `d₀` odd!
    exact ⟨d₀, (dyadic_unit_iff_odd d₀).mpr ⟨kd₀, hkd₀⟩, Or.inl (by rw [hcz_eq, hcz8])⟩

/-- Stage 2B 6th-vector quadratic list (`length = 15`), augmenting `extQuad M C Q₄ e₄` by
`cubicQuad (quarticCubic M e₃) e₄` so `quarticCubic M e₃` splits additively on `span(e₄, e₅)`. -/
noncomputable def extQuad5 {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q₄ : List (PolarizedQuadForm ℚ_[2] V)) (e₃ e₄ : V) :
    List (PolarizedQuadForm ℚ_[2] V) :=
  extQuad M C Q₄ e₄ ++ [cubicQuad (quarticCubic M e₃) e₄]

/-- Stage 2B 6th-vector linear list (`length = 35`), augmenting `extLin M C Q₄ L₄ e₄` by
`cubicLin (quarticCubic M e₃) e₄ e₄`. -/
noncomputable def extLin5 {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (M : QuadrilinearForm ℚ_[2] V) (C : Fin 3 → TrilinearForm ℚ_[2] V)
    (Q₄ : List (PolarizedQuadForm ℚ_[2] V)) (L₄ : List (V →ₗ[ℚ_[2]] ℚ_[2])) (e₃ e₄ : V) :
    List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
  extLin M C Q₄ L₄ e₄ ++ [cubicLin (quarticCubic M e₃) e₄ e₄]

/-- 6-vector splitting and nonvanishing lemma for `(B.vec 0, B.vec 1, B.vec 2, e₃, e₄, e₅)`. -/
lemma triple_comb_split_and_nz {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    {e₃ e₄ e₅ : V}
    (he₃ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃)
    (he₄ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₄)
    (he₅ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃) e₃ e₄)
      (extLin5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
        (extLin M (fun i => quarticCubic M (B.vec i))
          (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₃ e₄) e₅)
    (he₃_nz : quarticEval M e₃ ≠ 0) (he₄_nz : quarticEval M e₄ ≠ 0)
    (he₅_nz : quarticEval M e₅ ≠ 0)
    (x₃ x₄ x₅ : ℚ_[2]) (hxyz : x₃ ≠ 0 ∨ x₄ ≠ 0 ∨ x₅ ≠ 0) :
    (x₃ • e₃ + (x₄ • e₄ + x₅ • e₅) ≠ 0) ∧
    InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) (x₄ • e₄ + x₅ • e₅) ∧
    cubicEval (quarticCubic M e₃) (x₄ • e₄ + x₅ • e₅) =
      x₄ ^ 3 * cubicEval (quarticCubic M e₃) e₄ + x₅ ^ 3 * cubicEval (quarticCubic M e₃) e₅ ∧
    (∀ c : Fin 3 → ℚ_[2], (∑ i : Fin 3, c i • B.vec i) + (x₃ • e₃ + (x₄ • e₄ + x₅ • e₅)) ≠ 0) ∧
    (∀ c : Fin 3 → ℚ_[2],
      quarticEval M ((∑ i : Fin 3, c i • B.vec i) + (x₃ • e₃ + (x₄ • e₄ + x₅ • e₅))) =
        (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) +
          (x₃ ^ 4 * quarticEval M e₃ + x₄ ^ 4 * quarticEval M e₄ + x₅ ^ 4 * quarticEval M e₅ +
            x₃ * x₄ ^ 3 * cubicEval (quarticCubic M e₃) e₄ +
            x₃ * x₅ ^ 3 * cubicEval (quarticCubic M e₃) e₅ +
            x₄ * x₅ ^ 3 * cubicEval (quarticCubic M e₄) e₅)) := by
  let C := fun i : Fin 3 => quarticCubic M (B.vec i)
  let Q₃ := sortedQuadList M B.vec
  let L₃ := sortedLinList M B.vec
  let Q₄ := extQuad M C Q₃ e₃
  let L₄ := extLin M C Q₃ L₃ e₃
  have he₅_4 : InCQLSubspace C (extQuad M C Q₄ e₄) (extLin M C Q₄ L₄ e₄) e₅ :=
    inCQLSubspace_mono (fun _ hq => List.mem_append_left _ hq)
      (fun _ hφ => List.mem_append_left _ hφ) he₅
  obtain ⟨hlin45, hquad45, hcomb45⟩ := inCQLSubspace_comb M C Q₄ L₄ he₄ he₅_4
  have hcQ345 : cubicQuad (quarticCubic M e₃) e₄ e₅ = 0 :=
    he₅.2.1 _ (by simp [extQuad5])
  have hcL345 : cubicLin (quarticCubic M e₃) e₄ e₄ e₅ = 0 :=
    he₅.2.2 _ (by simp [extLin5])
  have hcub3_45 : cubicEval (quarticCubic M e₃) (x₄ • e₄ + x₅ • e₅) =
      x₄ ^ 3 * cubicEval (quarticCubic M e₃) e₄ + x₅ ^ 3 * cubicEval (quarticCubic M e₃) e₅ :=
    cubicEval_comb_of_orth (quarticCubic M e₃) hcL345 hcQ345 x₄ x₅
  have hw45_in4 : InCQLSubspace C Q₄ L₄ (x₄ • e₄ + x₅ • e₅) := hcomb45 x₄ x₅
  obtain ⟨hlin3_w, hquad3_w, hcomb3_w⟩ := inCQLSubspace_comb M C Q₃ L₃ he₃ hw45_in4
  have hv_ne : x₃ • e₃ + (x₄ • e₄ + x₅ • e₅) ≠ 0 := by
    intro h0
    let e_tr : Fin 3 → V := ![e₃, e₄, e₅]
    have hli := linearIndependent_of_quarticLinSym_zero M e_tr
      (fun i => by fin_cases i; exact he₃_nz; exact he₄_nz; exact he₅_nz)
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd hij (by decide)
        · exact he₄.2.2 (quarticLinSym M e₃ e₃ e₃) (List.mem_append_right _ (by simp))
        · exact he₅_4.2.2 (quarticLinSym M e₃ e₃ e₃)
            (sub_extLin M C Q₄ L₄ e₄ _ (List.mem_append_right _ (by simp)))
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact he₅_4.2.2 (quarticLinSym M e₄ e₄ e₄) (by simp [extLin])
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide))
      ![x₃, x₄, x₅]
      (by simpa [Fin.sum_univ_three, e_tr, add_assoc] using h0)
    rcases hxyz with hx3 | hx4 | hx5
    · exact hx3 (hli 0)
    · exact hx4 (hli 1)
    · exact hx5 (hli 2)
  have hv_ev_nz : quarticEval M (x₃ • e₃ + (x₄ • e₄ + x₅ • e₅)) ≠ 0 := hNoZero _ hv_ne
  have hv_in3 : InCQLSubspace C Q₃ L₃ (x₃ • e₃ + (x₄ • e₄ + x₅ • e₅)) := hcomb3_w x₃ 1
    |> fun h => by simpa [one_smul] using h
  refine ⟨hv_ne, hw45_in4, hcub3_45, fun c => (base_split_and_nz B hv_in3 hv_ev_nz c).1,
    fun c => ?_⟩
  rw [(base_split_and_nz B hv_in3 hv_ev_nz c).2]
  have h1s : x₃ • e₃ + (x₄ • e₄ + x₅ • e₅) =
      x₃ • e₃ + (1 : ℚ_[2]) • (x₄ • e₄ + x₅ • e₅) := by simp
  rw [h1s, quarticEval_skew_pair M hlin3_w hquad3_w x₃ 1,
    quarticEval_skew_pair M hlin45 hquad45 x₄ x₅, hcub3_45]
  ring

/-- **Stage 2B — Uniform Branch A**:
if both `cubicEval (quarticCubic M e₃) e₄ = 8 * d₃₄` and
`cubicEval (quarticCubic M e₃) e₅ = 8 * d₃₅` with `‖d₃₄‖ = ‖d₃₅‖ = 1` (for any levels
`l₄, l₅ < 4`), then choosing `ε ∈ {1, -1}` so `C₃(e₄ + ε • e₅) = 16 * u_c` forces
`16 ∣ F(e₄ + ε • e₅)` by the 5-vector pinning lemmas, and classical Hensel at `X = 0`
contradicts `hNoZero`. -/
lemma false_of_both_cubic_val_three {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {e₃ e₄ e₅ : V} {l₄ l₅ : ℕ} (hl₄ : l₄ < 4) (hl₅ : l₅ < 4)
    {u₃ u₄ u₅ d₃₄ d₃₅ : ℤ_[2]}
    (hu₃ : ‖u₃‖ = 1) (hu₄ : ‖u₄‖ = 1) (hu₅ : ‖u₅‖ = 1)
    (hd₃₄ : ‖d₃₄‖ = 1) (hd₃₅ : ‖d₃₅‖ = 1)
    (he₃ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃)
    (he₄ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₄)
    (he₅ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃) e₃ e₄)
      (extLin5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
        (extLin M (fun i => quarticCubic M (B.vec i))
          (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₃ e₄) e₅)
    (hev₃ : quarticEval M e₃ = (((2 : ℤ_[2]) ^ 3 * u₃ : ℤ_[2]) : ℚ_[2]))
    (hev₄ : quarticEval M e₄ = (((2 : ℤ_[2]) ^ l₄ * u₄ : ℤ_[2]) : ℚ_[2]))
    (hev₅ : quarticEval M e₅ = (((2 : ℤ_[2]) ^ l₅ * u₅ : ℤ_[2]) : ℚ_[2]))
    (hc₃₄ : cubicEval (quarticCubic M e₃) e₄ = ((8 * d₃₄ : ℤ_[2]) : ℚ_[2]))
    (hc₃₅ : cubicEval (quarticCubic M e₃) e₅ = ((8 * d₃₅ : ℤ_[2]) : ℚ_[2])) :
    False := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  have he₃_nz : quarticEval M e₃ ≠ 0 := eval_pow_unit_ne_zero hu₃ hev₃
  have he₄_nz : quarticEval M e₄ ≠ 0 := eval_pow_unit_ne_zero hu₄ hev₄
  have he₅_nz : quarticEval M e₅ ≠ 0 := eval_pow_unit_ne_zero hu₅ hev₅
  let C := fun i : Fin 3 => quarticCubic M (B.vec i)
  let Q₃ := sortedQuadList M B.vec
  let L₃ := sortedLinList M B.vec
  let Q₄ := extQuad M C Q₃ e₃
  let L₄ := extLin M C Q₃ L₃ e₃
  have he₅_4 : InCQLSubspace C (extQuad M C Q₄ e₄) (extLin M C Q₄ L₄ e₄) e₅ :=
    inCQLSubspace_mono (fun _ hq => List.mem_append_left _ hq)
      (fun _ hφ => List.mem_append_left _ hφ) he₅
  obtain ⟨hlin45, hquad45, _⟩ := inCQLSubspace_comb M C Q₄ L₄ he₄ he₅_4
  obtain ⟨cz₄₅, hcz₄₅_eq, _⟩ :=
    pairwise_cubic_val_dvd M hNoZero hl₄ hl₅ hu₄ hu₅ hev₄ hev₅ hlin45 hquad45
  obtain ⟨ε, u_c, hε, hu_c, hsum_uc⟩ :
      ∃ (ε u_c : ℤ_[2]), (ε = 1 ∨ ε = -1) ∧ ‖u_c‖ = 1 ∧ d₃₄ + ε * d₃₅ = 2 * u_c := by
    obtain ⟨a, ha⟩ := (dyadic_unit_iff_odd d₃₄).mp hd₃₄
    obtain ⟨b, hb⟩ := (dyadic_unit_iff_odd d₃₅).mp hd₃₅
    rcases dyadic_int_even_or_odd (a + b + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨-1, 1 + 2 * (k - b - 1), Or.inr rfl,
        (dyadic_unit_iff_odd _).mpr ⟨k - b - 1, rfl⟩, ?_⟩
      rw [ha, hb]; linear_combination 2 * hk
    · refine ⟨1, 1 + 2 * k, Or.inl rfl, (dyadic_unit_iff_odd _).mpr ⟨k, rfl⟩, ?_⟩
      rw [ha, hb]; linear_combination 2 * hk
  have hε3 : ε ^ 3 = ε := by rcases hε with rfl | rfl <;> norm_num
  have hε4 : ε ^ 4 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hv0_ne, hv_in4, hcub3_v, _, hv_split0⟩ :=
    triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
      0 1 (ε : ℚ_[2]) (Or.inr (Or.inl one_ne_zero))
  let v := (1 : ℚ_[2]) • e₄ + (ε : ℚ_[2]) • e₅
  have hv_ne : v ≠ 0 := by simpa [v] using hv0_ne
  have hcub3_v16 : cubicEval (quarticCubic M e₃) v = ((16 * u_c : ℤ_[2]) : ℚ_[2]) := by
    change cubicEval (quarticCubic M e₃) ((1 : ℚ_[2]) • e₄ + (ε : ℚ_[2]) • e₅) = _
    rw [hcub3_v, hc₃₄, hc₃₅]
    have hz : 1 ^ 3 * (8 * d₃₄) + ε ^ 3 * (8 * d₃₅) = 16 * u_c := by
      rw [hε3]
      calc 1 ^ 3 * (8 * d₃₄) + ε * (8 * d₃₅) = 8 * (d₃₄ + ε * d₃₅) := by ring
        _ = 16 * u_c := by rw [hsum_uc]; ring
    have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
    push_cast at hq ⊢
    linear_combination hq
  let qv : ℤ_[2] := (2 : ℤ_[2]) ^ l₄ * u₄ + (2 : ℤ_[2]) ^ l₅ * u₅ + ε * cz₄₅
  have hev_v : quarticEval M v = (qv : ℚ_[2]) := by
    have hs := hv_split0 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      zero_pow (by decide : 4 ≠ 0), zero_mul, one_pow, one_mul] at hs
    change quarticEval M v = _ at hs
    rw [hs, hev₄, hev₅, hcz₄₅_eq]
    have hz : (2 : ℤ_[2]) ^ l₄ * u₄ + ε ^ 4 * ((2 : ℤ_[2]) ^ l₅ * u₅) + ε ^ 3 * cz₄₅ = qv := by
      dsimp [qv]; rw [hε3, hε4]; ring
    have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
    push_cast at hq ⊢
    have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2coe] at hq ⊢
    linear_combination hq
  have hqv_ne : qv ≠ 0 := by
    intro h0; apply hNoZero v hv_ne; rw [hev_v, h0, PadicInt.coe_zero]
  obtain ⟨m, u_qv, hu_qv, hqv_pow⟩ := exists_dyadic_int_eq_two_pow_mul_unit hqv_ne
  have hm_ge4 : 4 ≤ m := by
    by_contra hlt
    have hm_lt4 : m < 4 := by omega
    have hn16 : ‖(16 * u_c : ℤ_[2])‖ = (1 / 16 : ℝ) := by
      have h16 : (16 * u_c : ℤ_[2]) = (2 : ℤ_[2]) ^ 4 * u_c := by ring
      rw [h16, norm_mul, norm_pow, dyadic_norm_two_int, hu_c]; norm_num
    by_cases hm3 : m < 3
    · obtain ⟨d, hd, hcd⟩ :=
        pin_cubic_against_level3_lt hNoZero B hB0 hB1 hB2 hm3 hu₃ hu_qv he₃ hv_in4 hev₃
          (by rw [hev_v, hqv_pow])
      have heq_z : (16 * u_c : ℤ_[2]) = 8 * d := Subtype.ext (hcub3_v16.symm.trans hcd)
      have hn8 : ‖(8 * d : ℤ_[2])‖ = (1 / 8 : ℝ) := by
        have h8 : (8 * d : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 * d := by ring
        rw [h8, norm_mul, norm_pow, dyadic_norm_two_int, hd]; norm_num
      rw [heq_z, hn8] at hn16
      linarith
    · have hm_eq3 : m = 3 := by omega
      obtain ⟨d, hd, hcd | hcd⟩ :=
        pin_cubic_against_level3_eq hNoZero B hB0 hB1 hB2 hu₃ hu_qv he₃ hv_in4 hev₃
          (by rw [hev_v, hqv_pow, hm_eq3])
      · have heq_z : (16 * u_c : ℤ_[2]) = 8 * d := Subtype.ext (hcub3_v16.symm.trans hcd)
        have hn8 : ‖(8 * d : ℤ_[2])‖ = (1 / 8 : ℝ) := by
          have h8 : (8 * d : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 * d := by ring
          rw [h8, norm_mul, norm_pow, dyadic_norm_two_int, hd]; norm_num
        rw [heq_z, hn8] at hn16
        linarith
      · have heq_z : (16 * u_c : ℤ_[2]) = 32 * d := Subtype.ext (hcub3_v16.symm.trans hcd)
        have hn32 : ‖(32 * d : ℤ_[2])‖ = (1 / 32 : ℝ) := by
          have h32 : (32 * d : ℤ_[2]) = (2 : ℤ_[2]) ^ 5 * d := by ring
          rw [h32, norm_mul, norm_pow, dyadic_norm_two_int, hd]; norm_num
        rw [heq_z, hn32] at hn16
        linarith
  have hqv16 : (16 : ℤ_[2]) ^ 1 ∣ qv := by
    have hexp : m = 4 + (m - 4) := by omega
    have hpow_m : (2 : ℤ_[2]) ^ m = (2 : ℤ_[2]) ^ (4 + (m - 4)) := congr_arg _ hexp
    exact ⟨(2 : ℤ_[2]) ^ (m - 4) * u_qv, by rw [hqv_pow, hpow_m, pow_add]; ring⟩
  obtain ⟨a₀, a₁, a₂, r_pref, hr_pref⟩ :=
    exists_prefix_cancel (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) 1 hqv16
  obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₃ 0 0 (2 * u_c) (16 * r_pref) 0 (by
    left
    have hval : u₃ * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + (2 * u_c) * 0 + 16 * r_pref =
        16 * r_pref := by ring
    have hval_le : ‖u₃ * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + (2 * u_c) * 0 + 16 * r_pref‖ ≤
        (1 / 16 : ℝ) := by
      rw [hval]
      have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (16 * r_pref) := ⟨r_pref, by ring⟩
      have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
      rw [← hp]
      exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd
    have hder : 4 * u₃ * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * 0 * 0 + 2 * u_c = 2 * u_c := by ring
    have hder_norm : ‖4 * u₃ * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * 0 * 0 + 2 * u_c‖ = (1 / 2 : ℝ) := by
      rw [hder, norm_mul, dyadic_norm_two_int, hu_c]; norm_num
    calc ‖u₃ * 0 ^ 4 + 0 * 0 ^ 3 + 0 * 0 ^ 2 + (2 * u_c) * 0 + 16 * r_pref‖
        ≤ 1 / 16 := hval_le
      _ < ‖4 * u₃ * 0 ^ 3 + 3 * 0 * 0 ^ 2 + 2 * 0 * 0 + 2 * u_c‖ ^ 2 := by
          rw [hder_norm]; norm_num)
  obtain ⟨_, _, _, hv_nz_z, hv_split_z⟩ :=
    triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
      (z : ℚ_[2]) 1 (ε : ℚ_[2]) (Or.inr (Or.inl one_ne_zero))
  let c3 : Fin 3 → ℚ_[2] := ![(a₀ : ℚ_[2]), (a₁ : ℚ_[2]), (a₂ : ℚ_[2])]
  have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
      ((z : ℚ_[2]) • e₃ + ((1 : ℚ_[2]) • e₄ + (ε : ℚ_[2]) • e₅))) = 0 := by
    rw [hv_split_z c3, Fin.sum_univ_three, he₀, he₁, he₂, hev₃, hev₄, hev₅,
      hc₃₄, hc₃₅, hcz₄₅_eq]
    have hz8 : (a₀ ^ 4 * B.unit 0 + a₁ ^ 4 * (2 * B.unit 1) + a₂ ^ 4 * (4 * B.unit 2)) +
        (z ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + 1 ^ 4 * ((2 : ℤ_[2]) ^ l₄ * u₄) +
          ε ^ 4 * ((2 : ℤ_[2]) ^ l₅ * u₅) + z * 1 ^ 3 * (8 * d₃₄) +
          z * ε ^ 3 * (8 * d₃₅) + 1 * ε ^ 3 * cz₄₅) = 0 := by
      rw [hε3, hε4]
      have hpr : B.unit 0 * a₀ ^ 4 + 2 * B.unit 1 * a₁ ^ 4 + 4 * B.unit 2 * a₂ ^ 4 + qv =
          8 * 16 * r_pref := by simpa using hr_pref
      have hzz : u₃ * z ^ 4 + (2 * u_c) * z + 16 * r_pref = 0 := by linear_combination hz
      dsimp [qv] at hpr
      linear_combination hpr + 8 * hzz + 8 * z * hsum_uc
    have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz8
    rw [PadicInt.coe_zero] at hq
    push_cast at hq ⊢
    have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2coe] at hq ⊢
    dsimp [c3]
    linear_combination hq
  exact hNoZero _ (hv_nz_z c3) h0_ev

/-- **Stage 2B — Uniform `(1, 2, X)` Helper**:
for any `l₄ < 4`, `l₅ = 3`, if `C₃(e₄) = 8 * c₃₄`, `C₃(e₅) = 32 * d₃₅`, and `C₄(e₅) = 8 * c₄₅`
with `‖c₄₅‖ = 1`, then evaluating along `1 • e₃ + 2 • e₄ + X • e₅` at `X = 1` with `k = 1` prefix
cancellation gives `‖P(1)‖ ≤ 1/16 < 1/4 = ‖P'(1)‖²`, contradicting `hNoZero`. -/
lemma false_of_c35_32_c45_odd {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {e₃ e₄ e₅ : V} {l₄ : ℕ}
    {u₃ u₄ u₅ c₃₄ d₃₅ c₄₅ : ℤ_[2]}
    (hu₃ : ‖u₃‖ = 1) (hu₄ : ‖u₄‖ = 1) (hu₅ : ‖u₅‖ = 1) (hc₄₅_norm : ‖c₄₅‖ = 1)
    (he₃ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃)
    (he₄ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₄)
    (he₅ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃) e₃ e₄)
      (extLin5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
        (extLin M (fun i => quarticCubic M (B.vec i))
          (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₃ e₄) e₅)
    (hev₃ : quarticEval M e₃ = (((2 : ℤ_[2]) ^ 3 * u₃ : ℤ_[2]) : ℚ_[2]))
    (hev₄ : quarticEval M e₄ = (((2 : ℤ_[2]) ^ l₄ * u₄ : ℤ_[2]) : ℚ_[2]))
    (hev₅ : quarticEval M e₅ = (((2 : ℤ_[2]) ^ 3 * u₅ : ℤ_[2]) : ℚ_[2]))
    (hc₃₄ : cubicEval (quarticCubic M e₃) e₄ = ((8 * c₃₄ : ℤ_[2]) : ℚ_[2]))
    (hc₃₅ : cubicEval (quarticCubic M e₃) e₅ = ((32 * d₃₅ : ℤ_[2]) : ℚ_[2]))
    (hc₄₅ : cubicEval (quarticCubic M e₄) e₅ = ((8 * c₄₅ : ℤ_[2]) : ℚ_[2])) :
    False := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  have he₃_nz : quarticEval M e₃ ≠ 0 := eval_pow_unit_ne_zero hu₃ hev₃
  have he₄_nz : quarticEval M e₄ ≠ 0 := eval_pow_unit_ne_zero hu₄ hev₄
  have he₅_nz : quarticEval M e₅ ≠ 0 := eval_pow_unit_ne_zero hu₅ hev₅
  obtain ⟨k₃, hk₃⟩ := (dyadic_unit_iff_odd u₃).mp hu₃
  obtain ⟨k₅, hk₅⟩ := (dyadic_unit_iff_odd u₅).mp hu₅
  obtain ⟨kc, hkc⟩ := (dyadic_unit_iff_odd c₄₅).mp hc₄₅_norm
  let S : ℤ_[2] :=
    8 * (u₅ + (4 * d₃₅ + 2 * c₄₅) + (u₃ + 2 * (2 : ℤ_[2]) ^ l₄ * u₄ + 8 * c₃₄))
  have hS16 : (16 : ℤ_[2]) ^ 1 ∣ S :=
    ⟨k₃ + k₅ + 1 + 2 * d₃₅ + c₄₅ + (2 : ℤ_[2]) ^ l₄ * u₄ + 4 * c₃₄, by
      dsimp [S]; rw [hk₃, hk₅]; ring⟩
  obtain ⟨a₀, a₁, a₂, r_pref, hr_pref⟩ :=
    exists_prefix_cancel (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) 1 hS16
  let c₃_poly : ℤ_[2] := 4 * d₃₅ + 2 * c₄₅
  let c₀_poly : ℤ_[2] := 16 * r_pref - u₅ - c₃_poly
  obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₅ c₃_poly 0 0 c₀_poly 1 (by
    left
    have hval : u₅ * 1 ^ 4 + c₃_poly * 1 ^ 3 + 0 * 1 ^ 2 + 0 * 1 + c₀_poly =
        16 * r_pref := by dsimp [c₀_poly]; ring
    have hval_le : ‖u₅ * 1 ^ 4 + c₃_poly * 1 ^ 3 + 0 * 1 ^ 2 + 0 * 1 + c₀_poly‖ ≤
        (1 / 16 : ℝ) := by
      rw [hval]
      have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (16 * r_pref) := ⟨r_pref, by ring⟩
      have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
      rw [← hp]
      exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd
    have hder_eq : 4 * u₅ * 1 ^ 3 + 3 * c₃_poly * 1 ^ 2 + 2 * 0 * 1 + 0 =
        (2 : ℤ_[2]) * (1 + 2 * (u₅ + 3 * d₃₅ + 1 + 3 * kc)) := by
      dsimp [c₃_poly]; rw [hkc]; ring
    have hu_d : ‖(1 + 2 * (u₅ + 3 * d₃₅ + 1 + 3 * kc) : ℤ_[2])‖ = 1 :=
      (dyadic_unit_iff_odd _).mpr ⟨u₅ + 3 * d₃₅ + 1 + 3 * kc, rfl⟩
    have hder_norm : ‖4 * u₅ * 1 ^ 3 + 3 * c₃_poly * 1 ^ 2 + 2 * 0 * 1 + 0‖ = (1 / 2 : ℝ) := by
      rw [hder_eq, norm_mul, dyadic_norm_two_int, hu_d]; norm_num
    calc ‖u₅ * 1 ^ 4 + c₃_poly * 1 ^ 3 + 0 * 1 ^ 2 + 0 * 1 + c₀_poly‖
        ≤ 1 / 16 := hval_le
      _ < ‖4 * u₅ * 1 ^ 3 + 3 * c₃_poly * 1 ^ 2 + 2 * 0 * 1 + 0‖ ^ 2 := by
          rw [hder_norm]; norm_num)
  obtain ⟨_, _, _, hv_nz, hv_split⟩ :=
    triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
      1 2 (z : ℚ_[2]) (Or.inl one_ne_zero)
  let c3 : Fin 3 → ℚ_[2] := ![(a₀ : ℚ_[2]), (a₁ : ℚ_[2]), (a₂ : ℚ_[2])]
  have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
      ((1 : ℚ_[2]) • e₃ + ((2 : ℚ_[2]) • e₄ + (z : ℚ_[2]) • e₅))) = 0 := by
    rw [hv_split c3, Fin.sum_univ_three, he₀, he₁, he₂, hev₃, hev₄, hev₅,
      hc₃₄, hc₃₅, hc₄₅]
    have hz8 : (a₀ ^ 4 * B.unit 0 + a₁ ^ 4 * (2 * B.unit 1) + a₂ ^ 4 * (4 * B.unit 2)) +
        (1 ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + 2 ^ 4 * ((2 : ℤ_[2]) ^ l₄ * u₄) +
          z ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₅) + 1 * 2 ^ 3 * (8 * c₃₄) +
          1 * z ^ 3 * (32 * d₃₅) + 2 * z ^ 3 * (8 * c₄₅)) = 0 := by
      have hpr : B.unit 0 * a₀ ^ 4 + 2 * B.unit 1 * a₁ ^ 4 + 4 * B.unit 2 * a₂ ^ 4 + S =
          8 * 16 * r_pref := by simpa using hr_pref
      have hzz : u₅ * z ^ 4 + c₃_poly * z ^ 3 + c₀_poly = 0 := by linear_combination hz
      dsimp [S, c₃_poly, c₀_poly] at hpr hzz
      linear_combination hpr + 8 * hzz
    have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz8
    rw [PadicInt.coe_zero] at hq
    push_cast at hq ⊢
    have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2coe] at hq ⊢
    dsimp [c3]
    linear_combination hq
  exact hNoZero _ (hv_nz c3) h0_ev

/-- **Stage 2B — `(5, 3, 3)` Helper (`l₄ = l₅ = 3`)**:
when `C₃(e₄) = 32 * d₃₄`, `C₃(e₅) = 8 * d₃₅`, and `C₄(e₅) = 8 * c₄₅` with all units odd, choosing
`ε ∈ {1, -1}` so `4 ∣ (d₃₅ + ε * c₄₅)` either kills `(1, ε, 0)` vs `(1, ε, 2)` via
`master_prefix_pivot_zero (k := 1)` or yields `a₅ ∈ {0, 2}` and `X₀ ∈ {1, 5}` where `k = 2`
prefix cancellation and Dumke Hensel produce a nontrivial zero. -/
lemma false_of_c34_32_c35_8_c45_odd {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {e₃ e₄ e₅ : V}
    {u₃ u₄ u₅ d₃₄ d₃₅ c₄₅ : ℤ_[2]}
    (hu₃ : ‖u₃‖ = 1) (hu₄ : ‖u₄‖ = 1) (hu₅ : ‖u₅‖ = 1)
    (hd₃₄ : ‖d₃₄‖ = 1) (hd₃₅ : ‖d₃₅‖ = 1) (hc₄₅_norm : ‖c₄₅‖ = 1)
    (he₃ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃)
    (he₄ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₄)
    (he₅ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃) e₃ e₄)
      (extLin5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
        (extLin M (fun i => quarticCubic M (B.vec i))
          (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₃ e₄) e₅)
    (hev₃ : quarticEval M e₃ = (((2 : ℤ_[2]) ^ 3 * u₃ : ℤ_[2]) : ℚ_[2]))
    (hev₄ : quarticEval M e₄ = (((2 : ℤ_[2]) ^ 3 * u₄ : ℤ_[2]) : ℚ_[2]))
    (hev₅ : quarticEval M e₅ = (((2 : ℤ_[2]) ^ 3 * u₅ : ℤ_[2]) : ℚ_[2]))
    (hc₃₄ : cubicEval (quarticCubic M e₃) e₄ = ((32 * d₃₄ : ℤ_[2]) : ℚ_[2]))
    (hc₃₅ : cubicEval (quarticCubic M e₃) e₅ = ((8 * d₃₅ : ℤ_[2]) : ℚ_[2]))
    (hc₄₅ : cubicEval (quarticCubic M e₄) e₅ = ((8 * c₄₅ : ℤ_[2]) : ℚ_[2])) :
    False := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  have he₃_nz : quarticEval M e₃ ≠ 0 := eval_pow_unit_ne_zero hu₃ hev₃
  have he₄_nz : quarticEval M e₄ ≠ 0 := eval_pow_unit_ne_zero hu₄ hev₄
  have he₅_nz : quarticEval M e₅ ≠ 0 := eval_pow_unit_ne_zero hu₅ hev₅
  obtain ⟨k₃, hk₃⟩ := (dyadic_unit_iff_odd u₃).mp hu₃
  obtain ⟨k₄, hk₄⟩ := (dyadic_unit_iff_odd u₄).mp hu₄
  obtain ⟨k₅, hk₅⟩ := (dyadic_unit_iff_odd u₅).mp hu₅
  obtain ⟨ε, m, hε, hsum_m⟩ :
      ∃ (ε m : ℤ_[2]), (ε = 1 ∨ ε = -1) ∧ d₃₅ + ε * c₄₅ = 4 * m := by
    obtain ⟨a, ha⟩ := (dyadic_unit_iff_odd d₃₅).mp hd₃₅
    obtain ⟨b, hb⟩ := (dyadic_unit_iff_odd c₄₅).mp hc₄₅_norm
    rcases dyadic_int_even_or_odd (a + b + 1) with ⟨m, hm⟩ | ⟨m', hm'⟩
    · refine ⟨1, m, Or.inl rfl, ?_⟩
      rw [ha, hb]; linear_combination 2 * hm
    · refine ⟨-1, m' - b, Or.inr rfl, ?_⟩
      rw [ha, hb]; linear_combination 2 * hm'
  have hε_ne : (ε : ℚ_[2]) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε_norm : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε3 : ε ^ 3 = ε := by rcases hε with rfl | rfl <;> norm_num
  have hε4 : ε ^ 4 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨hw₀_ne, _, _, hv_nz0, hv_split0⟩ :=
    triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
      1 (ε : ℚ_[2]) 0 (Or.inl one_ne_zero)
  obtain ⟨_, _, _, hv_nz2, hv_split2⟩ :=
    triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
      1 (ε : ℚ_[2]) 2 (Or.inl one_ne_zero)
  let w₀ := (1 : ℚ_[2]) • e₃ + ((ε : ℚ_[2]) • e₄ + (0 : ℚ_[2]) • e₅)
  let w₂ := (1 : ℚ_[2]) • e₃ + ((ε : ℚ_[2]) • e₄ + (2 : ℚ_[2]) • e₅)
  let q₀ : ℤ_[2] := 8 * (u₃ + u₄ + 4 * ε * d₃₄)
  let q₂ : ℤ_[2] := q₀ + 128 * (u₅ + 2 * m)
  have hq₀ : quarticEval M w₀ = (q₀ : ℚ_[2]) := by
    have hs := hv_split0 0
    rw [show (∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w₀ = w₀ by simp,
      show (∑ i : Fin 3, ((0 : Fin 3 → ℚ_[2]) i) ^ 4 * quarticEval M (B.vec i)) = 0 by simp,
      zero_add] at hs
    rw [hs, hev₃, hev₄, hev₅, hc₃₄, hc₃₅, hc₄₅]
    have hz : 1 ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + ε ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₄) +
        0 ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₅) + 1 * ε ^ 3 * (32 * d₃₄) +
        1 * 0 ^ 3 * (8 * d₃₅) + ε * 0 ^ 3 * (8 * c₄₅) = q₀ := by
      dsimp [q₀]; rw [hε3, hε4]; ring
    have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
    push_cast at hq ⊢
    have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2coe] at hq ⊢
    linear_combination hq
  have hq₂ : quarticEval M w₂ = (q₂ : ℚ_[2]) := by
    have hs := hv_split2 0
    rw [show (∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w₂ = w₂ by simp,
      show (∑ i : Fin 3, ((0 : Fin 3 → ℚ_[2]) i) ^ 4 * quarticEval M (B.vec i)) = 0 by simp,
      zero_add] at hs
    rw [hs, hev₃, hev₄, hev₅, hc₃₄, hc₃₅, hc₄₅]
    have hz : 1 ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + ε ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₄) +
        2 ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₅) + 1 * ε ^ 3 * (32 * d₃₄) +
        1 * 2 ^ 3 * (8 * d₃₅) + ε * 2 ^ 3 * (8 * c₄₅) = q₂ := by
      dsimp [q₂, q₀]; rw [hε3, hε4]
      linear_combination 64 * hsum_m
    have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
    push_cast at hq ⊢
    have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
    rw [h2coe] at hq ⊢
    linear_combination hq
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0; apply hNoZero w₀ hw₀_ne; rw [hq₀, h0, PadicInt.coe_zero]
  obtain ⟨v₀, u_q₀, hu_q₀, hq₀_pow⟩ := exists_dyadic_int_eq_two_pow_mul_unit hq₀_ne
  have hv₀_ge4 : 4 ≤ v₀ := by
    have hdvd4 : (2 : ℤ_[2]) ^ 4 ∣ q₀ :=
      ⟨k₃ + k₄ + 1 + 2 * ε * d₃₄, by dsimp [q₀]; rw [hk₃, hk₄]; ring⟩
    have hle : ‖q₀‖ ≤ (1 / 16 : ℝ) := by
      have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
      rw [← hp]
      exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd4
    have hn_pow : ‖q₀‖ = (1 / 2 : ℝ) ^ v₀ := by
      rw [hq₀_pow, norm_mul, norm_pow, dyadic_norm_two_int, hu_q₀, mul_one]
    rw [hn_pow] at hle
    by_contra hlt
    have hc : v₀ = 0 ∨ v₀ = 1 ∨ v₀ = 2 ∨ v₀ = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num at hle
  by_cases hv₀_lt7 : v₀ < 7
  · -- `4 ≤ v₀ < 7`: `master_prefix_pivot_zero (k := 1, l := v₀ - 4)` on `(w₀, w₂)`!
    let l₀ : ℕ := v₀ - 4
    have hl₀ : l₀ < 3 := by omega
    have hv₀_eq : v₀ = 4 * 1 + l₀ := by omega
    have hsplit₀ : ∀ c : Fin 3 → ℚ_[2],
        quarticEval M ((∑ i : Fin 3, c i • B.vec i) + w₀) =
          (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M w₀ := by
      intro c
      have hs0 := hv_split0 0
      rw [show (∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w₀ = w₀ by simp,
        show (∑ i : Fin 3, ((0 : Fin 3 → ℚ_[2]) i) ^ 4 * quarticEval M (B.vec i)) = 0 by simp,
        zero_add] at hs0
      rw [hv_split0 c, hs0]
    have hsplit₂ : ∀ c : Fin 3 → ℚ_[2],
        quarticEval M ((∑ i : Fin 3, c i • B.vec i) + w₂) =
          (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M w₂ := by
      intro c
      have hs0 := hv_split2 0
      rw [show (∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w₂ = w₂ by simp,
        show (∑ i : Fin 3, ((0 : Fin 3 → ℚ_[2]) i) ^ 4 * quarticEval M (B.vec i)) = 0 by simp,
        zero_add] at hs0
      rw [hv_split2 c, hs0]
    have hu_d : ‖(u₅ + 2 * m : ℤ_[2])‖ = 1 :=
      (dyadic_unit_iff_odd _).mpr ⟨k₅ + m, by rw [hk₅]; ring⟩
    obtain ⟨x, hx_ne, hx_ev⟩ :=
      master_prefix_pivot_zero M (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2)
        he₀ he₁ he₂ hsplit₀ hsplit₂ hv_nz0 hv_nz2 1 l₀ hl₀ hu_q₀ hu_d hq₀ hq₂
        (by rw [← hv₀_eq]; exact hq₀_pow)
        (by dsimp [q₂]; ring)
    exact hNoZero x hx_ne hx_ev
  · -- `7 ≤ v₀`: pick `a₅ ∈ {0, 2}` so `32 ∣ f₈(1)`, then `X₀ ∈ {1, 5}` + `k = 2` Dumke Hensel!
    let r₀ : ℤ_[2] := (2 : ℤ_[2]) ^ (v₀ - 7) * u_q₀
    have hq₀_128 : q₀ = 128 * r₀ := by
      have hexp : v₀ = 7 + (v₀ - 7) := by omega
      have hp : (2 : ℤ_[2]) ^ v₀ = (2 : ℤ_[2]) ^ (7 + (v₀ - 7)) := congr_arg _ hexp
      dsimp [r₀]
      rw [hq₀_pow, hp, pow_add]
      ring
    have hf₀_16 : u₃ + u₄ + 4 * ε * d₃₄ = 16 * r₀ := by
      have h8 : (8 : ℤ_[2]) * (u₃ + u₄ + 4 * ε * d₃₄) = 8 * (16 * r₀) := by
        calc 8 * (u₃ + u₄ + 4 * ε * d₃₄) = q₀ := rfl
          _ = 128 * r₀ := hq₀_128
          _ = 8 * (16 * r₀) := by ring
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) h8
      push_cast at hq
      exact Subtype.ext (by push_cast; exact mul_left_cancel₀ (by norm_num : (8 : ℚ_[2]) ≠ 0) hq)
    obtain ⟨a₅, b₅, s₁, ha₅_cube, hf₈_1⟩ :
        ∃ (a₅ b₅ s₁ : ℤ_[2]), a₅ ^ 3 = 8 * b₅ ∧
          u₃ * 1 ^ 4 + (4 * ε * d₃₄ + d₃₅ * a₅ ^ 3) * 1 +
            (u₄ + u₅ * a₅ ^ 4 + ε * c₄₅ * a₅ ^ 3) = 32 * s₁ := by
      rcases dyadic_int_even_or_odd r₀ with ⟨r₀', hr₀⟩ | ⟨r₀', hr₀⟩
      · refine ⟨0, 0, r₀', by ring, ?_⟩
        rw [hr₀] at hf₀_16
        linear_combination hf₀_16
      · refine ⟨2, 1, r₀' + k₅ + 1 + m, by ring, ?_⟩
        rw [hr₀] at hf₀_16
        rw [hk₅]
        linear_combination hf₀_16 + 8 * hsum_m
    let c₁_lin : ℤ_[2] := 4 * ε * d₃₄ + d₃₅ * a₅ ^ 3
    let c₀_base : ℤ_[2] := u₄ + u₅ * a₅ ^ 4 + ε * c₄₅ * a₅ ^ 3
    have hf₈_1' : u₃ * 1 ^ 4 + c₁_lin * 1 + c₀_base = 32 * s₁ := hf₈_1
    have hed_norm : ‖ε * d₃₄‖ = 1 := by rw [norm_mul, hε_norm, hd₃₄, mul_one]
    obtain ⟨k_ed, hk_ed⟩ := (dyadic_unit_iff_odd (ε * d₃₄)).mp hed_norm
    let dx₁ : ℤ_[2] := 4 * u₃ + c₁_lin
    let t₀ : ℤ_[2] := k₃ + k_ed + 1 + d₃₅ * b₅
    have hdx₁_8 : dx₁ = 8 * t₀ := by
      dsimp [dx₁, c₁_lin, t₀]
      rw [ha₅_cube, hk₃]
      linear_combination 4 * hk_ed
    obtain ⟨X₀, s_X, hf₈_X, hder_ge, hder_lt1⟩ :
        ∃ (X₀ s_X : ℤ_[2]),
          u₃ * X₀ ^ 4 + c₁_lin * X₀ + c₀_base = 32 * s_X ∧
          (1 / 16 : ℝ) ≤ ‖4 * u₃ * X₀ ^ 3 + c₁_lin‖ ∧
          ‖4 * u₃ * X₀ ^ 3 + c₁_lin‖ < 1 := by
      rcases dyadic_int_even_or_odd t₀ with ⟨t₁, ht₁⟩ | ⟨kt₀, hkt₀⟩
      · rcases dyadic_int_even_or_odd t₁ with ⟨t₂, ht₂⟩ | ⟨kt₁, hkt₁⟩
        · -- `32 ∣ dx₁`: switch to `X₀ = 5`!
          have hdx₁_32 : 4 * u₃ + c₁_lin = 32 * t₂ := by
            calc 4 * u₃ + c₁_lin = dx₁ := rfl
              _ = 8 * t₀ := hdx₁_8
              _ = 32 * t₂ := by rw [ht₁, ht₂]; ring
          refine ⟨5, s₁ + 4 * t₂ + 19 * u₃, ?_, ?_, ?_⟩
          · linear_combination hf₈_1' + 4 * hdx₁_32
          · have hder5 : 4 * u₃ * 5 ^ 3 + c₁_lin =
                (2 : ℤ_[2]) ^ 4 * (1 + 2 * (t₂ + 15 + 31 * k₃)) := by
              calc 4 * u₃ * 5 ^ 3 + c₁_lin = (4 * u₃ + c₁_lin) + 496 * u₃ := by ring
                _ = 32 * t₂ + 496 * (1 + 2 * k₃) := by rw [hdx₁_32, hk₃]
                _ = (2 : ℤ_[2]) ^ 4 * (1 + 2 * (t₂ + 15 + 31 * k₃)) := by ring
            have hu_d : ‖(1 + 2 * (t₂ + 15 + 31 * k₃) : ℤ_[2])‖ = 1 :=
              (dyadic_unit_iff_odd _).mpr ⟨t₂ + 15 + 31 * k₃, rfl⟩
            rw [hder5, norm_mul, norm_pow, dyadic_norm_two_int, hu_d]; norm_num
          · have hder5 : 4 * u₃ * 5 ^ 3 + c₁_lin =
                (2 : ℤ_[2]) ^ 4 * (1 + 2 * (t₂ + 15 + 31 * k₃)) := by
              calc 4 * u₃ * 5 ^ 3 + c₁_lin = (4 * u₃ + c₁_lin) + 496 * u₃ := by ring
                _ = 32 * t₂ + 496 * (1 + 2 * k₃) := by rw [hdx₁_32, hk₃]
                _ = (2 : ℤ_[2]) ^ 4 * (1 + 2 * (t₂ + 15 + 31 * k₃)) := by ring
            have hu_d : ‖(1 + 2 * (t₂ + 15 + 31 * k₃) : ℤ_[2])‖ = 1 :=
              (dyadic_unit_iff_odd _).mpr ⟨t₂ + 15 + 31 * k₃, rfl⟩
            rw [hder5, norm_mul, norm_pow, dyadic_norm_two_int, hu_d]; norm_num
        · -- `dx₁ = 16 * odd`: stay at `X₀ = 1`!
          have hder1 : 4 * u₃ * 1 ^ 3 + c₁_lin = (2 : ℤ_[2]) ^ 4 * t₁ := by
            calc 4 * u₃ * 1 ^ 3 + c₁_lin = dx₁ := by ring
              _ = 8 * t₀ := hdx₁_8
              _ = (2 : ℤ_[2]) ^ 4 * t₁ := by rw [ht₁]; ring
          have hu_t₁ : ‖t₁‖ = 1 := (dyadic_unit_iff_odd t₁).mpr ⟨kt₁, hkt₁⟩
          refine ⟨1, s₁, hf₈_1', ?_, ?_⟩
          · rw [hder1, norm_mul, norm_pow, dyadic_norm_two_int, hu_t₁]; norm_num
          · rw [hder1, norm_mul, norm_pow, dyadic_norm_two_int, hu_t₁]; norm_num
      · -- `dx₁ = 8 * odd`: stay at `X₀ = 1`!
        have hder1 : 4 * u₃ * 1 ^ 3 + c₁_lin = (2 : ℤ_[2]) ^ 3 * t₀ := by
          calc 4 * u₃ * 1 ^ 3 + c₁_lin = dx₁ := by ring
            _ = (2 : ℤ_[2]) ^ 3 * t₀ := by rw [hdx₁_8]; ring
        have hu_t₀ : ‖t₀‖ = 1 := (dyadic_unit_iff_odd t₀).mpr ⟨kt₀, hkt₀⟩
        refine ⟨1, s₁, hf₈_1', ?_, ?_⟩
        · rw [hder1, norm_mul, norm_pow, dyadic_norm_two_int, hu_t₀]; norm_num
        · rw [hder1, norm_mul, norm_pow, dyadic_norm_two_int, hu_t₀]; norm_num
    let S : ℤ_[2] := 8 * (u₃ * X₀ ^ 4 + c₁_lin * X₀ + c₀_base)
    have hS256 : (16 : ℤ_[2]) ^ 2 ∣ S :=
      ⟨s_X, by dsimp [S]; rw [hf₈_X]; ring⟩
    obtain ⟨a₀, a₁, a₂, r_pref, hr_pref⟩ :=
      exists_prefix_cancel (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2) 2 hS256
    let c₀_poly : ℤ_[2] := 256 * r_pref - u₃ * X₀ ^ 4 - c₁_lin * X₀
    obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₃ 0 0 c₁_lin c₀_poly X₀ (by
      right
      have hval : u₃ * X₀ ^ 4 + 0 * X₀ ^ 3 + 0 * X₀ ^ 2 + c₁_lin * X₀ + c₀_poly =
          (2 : ℤ_[2]) ^ 8 * r_pref := by dsimp [c₀_poly]; ring
      have hval_le : ‖u₃ * X₀ ^ 4 + 0 * X₀ ^ 3 + 0 * X₀ ^ 2 + c₁_lin * X₀ + c₀_poly‖ ≤
          (1 / 256 : ℝ) := by
        rw [hval]
        have hdvd : (2 : ℤ_[2]) ^ 8 ∣ ((2 : ℤ_[2]) ^ 8 * r_pref) := ⟨r_pref, rfl⟩
        have hp : ((1 / 2 : ℝ) ^ 8) = (1 / 256 : ℝ) := by norm_num
        rw [← hp]
        exact (padicInt_two_pow_dvd_iff_norm_le 8 _).mp hdvd
      have hder_eq : 4 * u₃ * X₀ ^ 3 + 3 * 0 * X₀ ^ 2 + 2 * 0 * X₀ + c₁_lin =
          4 * u₃ * X₀ ^ 3 + c₁_lin := by ring
      refine ⟨?_, ?_, ?_, ⟨3 * u₃ * X₀ ^ 2, by ring⟩⟩
      · rw [hder_eq]; nlinarith
      · rw [hder_eq]; linarith
      · rw [hder_eq]; exact hder_lt1)
    obtain ⟨_, _, _, hv_nz_z, hv_split_z⟩ :=
      triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
        (z : ℚ_[2]) (ε : ℚ_[2]) (a₅ : ℚ_[2]) (Or.inr (Or.inl hε_ne))
    let c3 : Fin 3 → ℚ_[2] := ![(a₀ : ℚ_[2]), (a₁ : ℚ_[2]), (a₂ : ℚ_[2])]
    have h0_ev : quarticEval M ((∑ i : Fin 3, c3 i • B.vec i) +
        ((z : ℚ_[2]) • e₃ + ((ε : ℚ_[2]) • e₄ + (a₅ : ℚ_[2]) • e₅))) = 0 := by
      rw [hv_split_z c3, Fin.sum_univ_three, he₀, he₁, he₂, hev₃, hev₄, hev₅,
        hc₃₄, hc₃₅, hc₄₅]
      have hz8 : (a₀ ^ 4 * B.unit 0 + a₁ ^ 4 * (2 * B.unit 1) + a₂ ^ 4 * (4 * B.unit 2)) +
          (z ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₃) + ε ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₄) +
            a₅ ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₅) + z * ε ^ 3 * (32 * d₃₄) +
            z * a₅ ^ 3 * (8 * d₃₅) + ε * a₅ ^ 3 * (8 * c₄₅)) = 0 := by
        rw [hε3, hε4]
        have hpr : B.unit 0 * a₀ ^ 4 + 2 * B.unit 1 * a₁ ^ 4 + 4 * B.unit 2 * a₂ ^ 4 + S =
            8 * 256 * r_pref := by linear_combination hr_pref
        have hzz : u₃ * z ^ 4 + c₁_lin * z + c₀_poly = 0 := by linear_combination hz
        dsimp [S, c₁_lin, c₀_base, c₀_poly] at hpr hzz
        linear_combination hpr + 8 * hzz
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz8
      rw [PadicInt.coe_zero] at hq
      push_cast at hq ⊢
      have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [h2coe] at hq ⊢
      dsimp [c3]
      linear_combination hq
    exact hNoZero _ (hv_nz_z c3) h0_ev

/-- **Stage 2B — Branch B Helper (`l₄ < 3`, `l₅ = 3`)**:
eliminates `(e₄, e₅)` when `l₄ < 3` and `l₅ = 3`. -/
lemma false_of_branchB {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {e₃ e₄ e₅ : V} {l₄ : ℕ} (hl₄_lt3 : l₄ < 3)
    {u₃ u₄ u₅ : ℤ_[2]} (hu₃ : ‖u₃‖ = 1) (hu₄ : ‖u₄‖ = 1) (hu₅ : ‖u₅‖ = 1)
    (he₃ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃)
    (he₄ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₄)
    (he₅ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃) e₃ e₄)
      (extLin5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
        (extLin M (fun i => quarticCubic M (B.vec i))
          (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₃ e₄) e₅)
    (hev₃ : quarticEval M e₃ = (((2 : ℤ_[2]) ^ 3 * u₃ : ℤ_[2]) : ℚ_[2]))
    (hev₄ : quarticEval M e₄ = (((2 : ℤ_[2]) ^ l₄ * u₄ : ℤ_[2]) : ℚ_[2]))
    (hev₅ : quarticEval M e₅ = (((2 : ℤ_[2]) ^ 3 * u₅ : ℤ_[2]) : ℚ_[2])) :
    False := by
  obtain ⟨he₀, he₁, he₂⟩ := base012_eval_forms B hB0 hB1 hB2
  have he₃_nz : quarticEval M e₃ ≠ 0 := eval_pow_unit_ne_zero hu₃ hev₃
  have he₄_nz : quarticEval M e₄ ≠ 0 := eval_pow_unit_ne_zero hu₄ hev₄
  have he₅_nz : quarticEval M e₅ ≠ 0 := eval_pow_unit_ne_zero hu₅ hev₅
  let C := fun i : Fin 3 => quarticCubic M (B.vec i)
  let Q₃ := sortedQuadList M B.vec
  let L₃ := sortedLinList M B.vec
  let Q₄ := extQuad M C Q₃ e₃
  let L₄ := extLin M C Q₃ L₃ e₃
  have he₅_4 : InCQLSubspace C (extQuad M C Q₄ e₄) (extLin M C Q₄ L₄ e₄) e₅ :=
    inCQLSubspace_mono (fun _ hq => List.mem_append_left _ hq)
      (fun _ hφ => List.mem_append_left _ hφ) he₅
  have he₅_in4 : InCQLSubspace C Q₄ L₄ e₅ :=
    inCQLSubspace_mono (sub_extQuad M C Q₄ e₄) (sub_extLin M C Q₄ L₄ e₄) he₅_4
  obtain ⟨hlin45, hquad45, _⟩ := inCQLSubspace_comb M C Q₄ L₄ he₄ he₅_4
  obtain ⟨cz₄₅, hcz₄₅_eq, hcz₄₅_dvd⟩ :=
    pairwise_cubic_val_dvd M hNoZero (by omega) (by decide) hu₄ hu₅ hev₄ hev₅ hlin45 hquad45
  obtain ⟨d₃₄, hd₃₄, hc₃₄⟩ :=
    pin_cubic_against_level3_lt hNoZero B hB0 hB1 hB2 hl₄_lt3 hu₃ hu₄ he₃ he₄ hev₃ hev₄
  obtain ⟨d₃₅, hd₃₅, hc₃₅ | hc₃₅⟩ :=
    pin_cubic_against_level3_eq hNoZero B hB0 hB1 hB2 hu₃ hu₅ he₃ he₅_in4 hev₃ hev₅
  · exact false_of_both_cubic_val_three hNoZero B hB0 hB1 hB2 (by omega) (by decide) hu₃ hu₄ hu₅
      hd₃₄ hd₃₅ he₃ he₄ he₅ hev₃ hev₄ hev₅ hc₃₄ hc₃₅
  · have hdvd2 : (2 : ℤ_[2]) ^ 2 ∣ cz₄₅ :=
      dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (by omega : 2 ≤ (l₄ + 3 * 3 + 1) / 4)) hcz₄₅_dvd
    rcases hdvd2 with ⟨c₀, hc₀⟩
    have hcz₄₅_4 : cz₄₅ = 4 * c₀ := by
      have : (2 : ℤ_[2]) ^ 2 = 4 := by ring
      rw [this] at hc₀; exact hc₀
    rcases dyadic_int_even_or_odd c₀ with ⟨c₄₅, hc₄₅_2⟩ | ⟨kc₀, hkc₀⟩
    · have hcz₄₅_8 : cz₄₅ = 8 * c₄₅ := by rw [hcz₄₅_4, hc₄₅_2]; ring
      rcases dyadic_int_even_or_odd c₄₅ with ⟨c₄₅', hc₄₅_ev⟩ | ⟨kc₄₅, hkc₄₅⟩
      · have hcz₄₅_16 : cz₄₅ = 16 * c₄₅' := by rw [hcz₄₅_8, hc₄₅_ev]; ring
        obtain ⟨k₅, hk₅⟩ := (dyadic_unit_iff_odd u₅).mp hu₅
        obtain ⟨_, _, _, hv_nz0, hv_split0⟩ :=
          triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
            0 1 0 (Or.inr (Or.inl one_ne_zero))
        obtain ⟨_, _, _, hv_nz1, hv_split1⟩ :=
          triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
            0 1 1 (Or.inr (Or.inl one_ne_zero))
        let w₀ := (0 : ℚ_[2]) • e₃ + ((1 : ℚ_[2]) • e₄ + (0 : ℚ_[2]) • e₅)
        let w₁ := (0 : ℚ_[2]) • e₃ + ((1 : ℚ_[2]) • e₄ + (1 : ℚ_[2]) • e₅)
        let q₀ : ℤ_[2] := (2 : ℤ_[2]) ^ l₄ * u₄
        let q₁ : ℤ_[2] := (2 : ℤ_[2]) ^ l₄ * u₄ + 8 * u₅ + 16 * c₄₅'
        have hq₀ : quarticEval M w₀ = (q₀ : ℚ_[2]) := by
          dsimp [w₀]; rw [zero_smul, zero_add, zero_smul, add_zero, one_smul, hev₄]
        have hq₁ : quarticEval M w₁ = (q₁ : ℚ_[2]) := by
          have hs := hv_split1 0
          rw [show (∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w₁ = w₁ by simp,
            show (∑ i : Fin 3, ((0 : Fin 3 → ℚ_[2]) i) ^ 4 * quarticEval M (B.vec i)) = 0 by simp,
            zero_add] at hs
          rw [hs, hev₄, hev₅, hcz₄₅_eq]
          have hz : 0 ^ 4 * quarticEval M e₃ + 1 ^ 4 * (((2 : ℤ_[2]) ^ l₄ * u₄ : ℤ_[2]) : ℚ_[2]) +
              1 ^ 4 * (((2 : ℤ_[2]) ^ 3 * u₅ : ℤ_[2]) : ℚ_[2]) +
              0 * 1 ^ 3 * cubicEval (quarticCubic M e₃) e₄ +
              0 * 1 ^ 3 * cubicEval (quarticCubic M e₃) e₅ +
              1 * 1 ^ 3 * (cz₄₅ : ℚ_[2]) = (q₁ : ℚ_[2]) := by
            have hz0 : (2 : ℤ_[2]) ^ l₄ * u₄ + (2 : ℤ_[2]) ^ 3 * u₅ + cz₄₅ = q₁ := by
              dsimp [q₁]; rw [hcz₄₅_16]; ring
            have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz0
            push_cast at hq ⊢
            have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
            rw [h2coe] at hq ⊢
            linear_combination hq
          exact hz
        have hsplit₀ : ∀ c : Fin 3 → ℚ_[2],
            quarticEval M ((∑ i : Fin 3, c i • B.vec i) + w₀) =
              (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M w₀ := by
          intro c
          have hs0 := hv_split0 0
          rw [show (∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w₀ = w₀ by simp,
            show (∑ i : Fin 3, ((0 : Fin 3 → ℚ_[2]) i) ^ 4 * quarticEval M (B.vec i)) = 0 by simp,
            zero_add] at hs0
          rw [hv_split0 c, hs0]
        have hsplit₁ : ∀ c : Fin 3 → ℚ_[2],
            quarticEval M ((∑ i : Fin 3, c i • B.vec i) + w₁) =
              (∑ i : Fin 3, (c i) ^ 4 * quarticEval M (B.vec i)) + quarticEval M w₁ := by
          intro c
          have hs0 := hv_split1 0
          rw [show (∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w₁ = w₁ by simp,
            show (∑ i : Fin 3, ((0 : Fin 3 → ℚ_[2]) i) ^ 4 * quarticEval M (B.vec i)) = 0 by simp,
            zero_add] at hs0
          rw [hv_split1 c, hs0]
        have hu_d : ‖(u₅ + 2 * c₄₅' : ℤ_[2])‖ = 1 :=
          (dyadic_unit_iff_odd _).mpr ⟨k₅ + c₄₅', by rw [hk₅]; ring⟩
        obtain ⟨x, hx_ne, hx_ev⟩ :=
          master_prefix_pivot_zero M (B.unit_norm 0) (B.unit_norm 1) (B.unit_norm 2)
            he₀ he₁ he₂ hsplit₀ hsplit₁ hv_nz0 hv_nz1 0 l₄ hl₄_lt3 hu₄ hu_d hq₀ hq₁
            (by dsimp [q₀]; simp)
            (by dsimp [q₀, q₁]; ring)
        exact hNoZero x hx_ne hx_ev
      · exact false_of_c35_32_c45_odd hNoZero B hB0 hB1 hB2 hu₃ hu₄ hu₅
          ((dyadic_unit_iff_odd c₄₅).mpr ⟨kc₄₅, hkc₄₅⟩) he₃ he₄ he₅ hev₃ hev₄ hev₅
          hc₃₄ hc₃₅ (by rw [hcz₄₅_eq, hcz₄₅_8])
    · obtain ⟨k₅, hk₅⟩ := (dyadic_unit_iff_odd u₅).mp hu₅
      let c₄_poly : ℤ_[2] := 2 * (2 : ℤ_[2]) ^ l₄ * u₄
      obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel c₄_poly 0 0 c₀ u₅ 1 (by
        left
        have hval_ev : (2 : ℤ_[2]) ^ 1 ∣
            (c₄_poly * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + c₀ * 1 + u₅) :=
          ⟨(2 : ℤ_[2]) ^ l₄ * u₄ + kc₀ + k₅ + 1, by
            dsimp [c₄_poly]; rw [hkc₀, hk₅]; ring⟩
        have hval_le : ‖c₄_poly * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + c₀ * 1 + u₅‖ ≤
            (1 / 2 : ℝ) := by
          simpa using (padicInt_two_pow_dvd_iff_norm_le 1 _).mp hval_ev
        have hder_unit : ‖4 * c₄_poly * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + c₀‖ = 1 :=
          (dyadic_unit_iff_odd _).mpr ⟨2 * c₄_poly + kc₀, by rw [hkc₀]; ring⟩
        calc ‖c₄_poly * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + c₀ * 1 + u₅‖
            ≤ 1 / 2 := hval_le
          _ < ‖4 * c₄_poly * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + c₀‖ ^ 2 := by
              rw [hder_unit]; norm_num)
      obtain ⟨hv_ne, _, _, _, hv_split⟩ :=
        triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
          0 ((2 * z : ℤ_[2]) : ℚ_[2]) 1 (Or.inr (Or.inr one_ne_zero))
      let w_z := (0 : ℚ_[2]) • e₃ + ((((2 * z : ℤ_[2]) : ℚ_[2])) • e₄ + (1 : ℚ_[2]) • e₅)
      have hs := hv_split 0
      change quarticEval M ((∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w_z) = _ at hs
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
        zero_pow (by decide : 4 ≠ 0), zero_mul] at hs
      have h0_ev : quarticEval M w_z = 0 := by
        rw [hs, hev₄, hev₅, hcz₄₅_eq]
        have hz8 : (2 * z) ^ 4 * ((2 : ℤ_[2]) ^ l₄ * u₄) +
            1 ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₅) + (2 * z) * 1 ^ 3 * cz₄₅ = 0 := by
          rw [hcz₄₅_4]
          have hzz : c₄_poly * z ^ 4 + c₀ * z + u₅ = 0 := by linear_combination hz
          dsimp [c₄_poly] at hzz
          linear_combination 8 * hzz
        have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz8
        rw [PadicInt.coe_zero] at hq
        push_cast at hq ⊢
        have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
        rw [h2coe] at hq ⊢
        linear_combination hq
      exact hNoZero _ hv_ne h0_ev

/-- **Stage 2B — Branch C Helper (`l₄ = 3`, `l₅ = 3`)**:
eliminates `(e₄, e₅)` when `l₄ = l₅ = 3` and `(Q₄, L₄)` contains no levels `< 3`. -/
lemma false_of_branchC {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    {M : QuadrilinearForm ℚ_[2] V}
    (hNoZero : ∀ x : V, x ≠ 0 → quarticEval M x ≠ 0)
    (B : NormOrthTuple M 3)
    (hB0 : B.lvl 0 = 0) (hB1 : B.lvl 1 = 1) (hB2 : B.lvl 2 = 2)
    {e₃ e₄ e₅ : V}
    {u₃ u₄ u₅ : ℤ_[2]} (hu₃ : ‖u₃‖ = 1) (hu₄ : ‖u₄‖ = 1) (hu₅ : ‖u₅‖ = 1)
    (he₃ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃)
    (he₄ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₄)
    (he₅ : InCQLSubspace (fun i => quarticCubic M (B.vec i))
      (extQuad5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃) e₃ e₄)
      (extLin5 M (fun i => quarticCubic M (B.vec i))
        (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
        (extLin M (fun i => quarticCubic M (B.vec i))
          (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) e₃ e₄) e₅)
    (hmin₄ : ∀ l' < 3, ¬ HasNormLevel M (fun i => quarticCubic M (B.vec i))
      (extQuad M (fun i => quarticCubic M (B.vec i)) (sortedQuadList M B.vec) e₃)
      (extLin M (fun i => quarticCubic M (B.vec i))
        (sortedQuadList M B.vec) (sortedLinList M B.vec) e₃) l')
    (hev₃ : quarticEval M e₃ = (((2 : ℤ_[2]) ^ 3 * u₃ : ℤ_[2]) : ℚ_[2]))
    (hev₄ : quarticEval M e₄ = (((2 : ℤ_[2]) ^ 3 * u₄ : ℤ_[2]) : ℚ_[2]))
    (hev₅ : quarticEval M e₅ = (((2 : ℤ_[2]) ^ 3 * u₅ : ℤ_[2]) : ℚ_[2])) :
    False := by
  have he₃_nz : quarticEval M e₃ ≠ 0 := eval_pow_unit_ne_zero hu₃ hev₃
  have he₄_nz : quarticEval M e₄ ≠ 0 := eval_pow_unit_ne_zero hu₄ hev₄
  have he₅_nz : quarticEval M e₅ ≠ 0 := eval_pow_unit_ne_zero hu₅ hev₅
  let C := fun i : Fin 3 => quarticCubic M (B.vec i)
  let Q₃ := sortedQuadList M B.vec
  let L₃ := sortedLinList M B.vec
  let Q₄ := extQuad M C Q₃ e₃
  let L₄ := extLin M C Q₃ L₃ e₃
  have he₅_4 : InCQLSubspace C (extQuad M C Q₄ e₄) (extLin M C Q₄ L₄ e₄) e₅ :=
    inCQLSubspace_mono (fun _ hq => List.mem_append_left _ hq)
      (fun _ hφ => List.mem_append_left _ hφ) he₅
  have he₅_in4 : InCQLSubspace C Q₄ L₄ e₅ :=
    inCQLSubspace_mono (sub_extQuad M C Q₄ e₄) (sub_extLin M C Q₄ L₄ e₄) he₅_4
  obtain ⟨hlin45, hquad45, _⟩ := inCQLSubspace_comb M C Q₄ L₄ he₄ he₅_4
  obtain ⟨cz₄₅, hcz₄₅_eq, hcz₄₅_dvd⟩ :=
    pairwise_cubic_val_dvd M hNoZero (by decide) (by decide) hu₄ hu₅ hev₄ hev₅ hlin45 hquad45
  have hdvd3 : (2 : ℤ_[2]) ^ 3 ∣ cz₄₅ := by simpa using hcz₄₅_dvd
  rcases hdvd3 with ⟨c₄₅, hc₄₅_3⟩
  have hcz₄₅_8 : cz₄₅ = 8 * c₄₅ := by
    have : (2 : ℤ_[2]) ^ 3 = 8 := by ring
    rw [this] at hc₄₅_3; exact hc₄₅_3
  rcases dyadic_int_even_or_odd c₄₅ with ⟨c₄₅', hc₄₅_ev⟩ | ⟨kc₄₅, hkc₄₅⟩
  · have hcz₄₅_16 : cz₄₅ = 16 * c₄₅' := by rw [hcz₄₅_8, hc₄₅_ev]; ring
    obtain ⟨k₄, hk₄⟩ := (dyadic_unit_iff_odd u₄).mp hu₄
    obtain ⟨k₅, hk₅⟩ := (dyadic_unit_iff_odd u₅).mp hu₅
    have hdvd16 : ∀ ε : ℤ_[2], (ε = 1 ∨ ε = -1) →
        ∃ m_q : ℤ_[2], u₄ + u₅ + 2 * ε * c₄₅' = 16 * m_q := by
      intro ε hε
      have hε3 : ε ^ 3 = ε := by rcases hε with rfl | rfl <;> norm_num
      have hε4 : ε ^ 4 = 1 := by rcases hε with rfl | rfl <;> norm_num
      obtain ⟨hv0_ne, hv_in4, _, _, hv_split⟩ :=
        triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
          0 1 (ε : ℚ_[2]) (Or.inr (Or.inl one_ne_zero))
      let v_ε := (1 : ℚ_[2]) • e₄ + (ε : ℚ_[2]) • e₅
      have hv_ne : v_ε ≠ 0 := by simpa [v_ε] using hv0_ne
      let q_ε : ℤ_[2] := 8 * (u₄ + u₅ + 2 * ε * c₄₅')
      have hev_v : quarticEval M v_ε = (q_ε : ℚ_[2]) := by
        have hs := hv_split 0
        change quarticEval M
          ((∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + ((0 : ℚ_[2]) • e₃ + v_ε)) = _ at hs
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
          zero_pow (by decide : 4 ≠ 0), zero_mul] at hs
        rw [hs, hev₄, hev₅, hcz₄₅_eq]
        have hz : 1 ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₄) + ε ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₅) +
            1 * ε ^ 3 * cz₄₅ = q_ε := by
          dsimp [q_ε]; rw [hε3, hε4, hcz₄₅_16]; ring
        have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
        push_cast at hq ⊢
        have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
        rw [h2coe] at hq ⊢
        linear_combination hq
      have hq_ne : q_ε ≠ 0 := by
        intro h0; apply hNoZero v_ε hv_ne; rw [hev_v, h0, PadicInt.coe_zero]
      obtain ⟨m, u_q, hu_q, hq_pow⟩ := exists_dyadic_int_eq_two_pow_mul_unit hq_ne
      have hhas := hasNormLevel_mod_four_of_pow_eval hv_in4 m hu_q (by rw [hev_v, hq_pow])
      have hm_mod : m % 4 = 3 := by
        have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
        by_contra hne3
        exact hmin₄ (m % 4) (by omega) hhas
      have hm_ge4 : 4 ≤ m := by
        have hdvd4 : (2 : ℤ_[2]) ^ 4 ∣ q_ε :=
          ⟨k₄ + k₅ + 1 + ε * c₄₅', by dsimp [q_ε]; rw [hk₄, hk₅]; ring⟩
        have hle : ‖q_ε‖ ≤ (1 / 16 : ℝ) := by
          have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
          rw [← hp]
          exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd4
        have hn_pow : ‖q_ε‖ = (1 / 2 : ℝ) ^ m := by
          rw [hq_pow, norm_mul, norm_pow, dyadic_norm_two_int, hu_q, mul_one]
        rw [hn_pow] at hle
        by_contra hlt4
        have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl <;> norm_num at hle
      have hm_ge7 : 7 ≤ m := by omega
      let m_q : ℤ_[2] := (2 : ℤ_[2]) ^ (m - 7) * u_q
      refine ⟨m_q, ?_⟩
      have h8 : (8 : ℤ_[2]) * (u₄ + u₅ + 2 * ε * c₄₅') = 8 * (16 * m_q) := by
        have hexp : m = 7 + (m - 7) := by omega
        have hp : (2 : ℤ_[2]) ^ m = (2 : ℤ_[2]) ^ (7 + (m - 7)) := congr_arg _ hexp
        calc 8 * (u₄ + u₅ + 2 * ε * c₄₅') = q_ε := rfl
          _ = (2 : ℤ_[2]) ^ m * u_q := hq_pow
          _ = (2 : ℤ_[2]) ^ (7 + (m - 7)) * u_q := by rw [hp]
          _ = 8 * (16 * m_q) := by dsimp [m_q]; rw [pow_add]; ring
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) h8
      push_cast at hq
      exact Subtype.ext
        (by push_cast; exact mul_left_cancel₀ (by norm_num : (8 : ℚ_[2]) ≠ 0) hq)
    obtain ⟨m_plus, hplus⟩ := hdvd16 1 (Or.inl rfl)
    obtain ⟨m_minus, hminus⟩ := hdvd16 (-1) (Or.inr rfl)
    have h2c' : 2 * c₄₅' = 8 * (m_plus - m_minus) := by
      have h2 : (2 : ℤ_[2]) * (2 * c₄₅') = 2 * (8 * (m_plus - m_minus)) := by
        linear_combination hplus - hminus
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) h2
      push_cast at hq
      exact Subtype.ext
        (by push_cast; exact mul_left_cancel₀ (by norm_num : (2 : ℚ_[2]) ≠ 0) hq)
    obtain ⟨z, hz⟩ := exists_quartic_poly_root_of_hensel u₄ 0 0
      (8 * (m_plus - m_minus)) u₅ 1 (by
      right
      have hval : u₄ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 +
          (8 * (m_plus - m_minus)) * 1 + u₅ = 16 * m_plus := by
        linear_combination hplus - h2c'
      have hval_le : ‖u₄ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 +
          (8 * (m_plus - m_minus)) * 1 + u₅‖ ≤ (1 / 16 : ℝ) := by
        rw [hval]
        have hdvd : (2 : ℤ_[2]) ^ 4 ∣ (16 * m_plus) := ⟨m_plus, by ring⟩
        have hp : ((1 / 2 : ℝ) ^ 4) = (1 / 16 : ℝ) := by norm_num
        rw [← hp]
        exact (padicInt_two_pow_dvd_iff_norm_le 4 _).mp hdvd
      have hder_eq : 4 * u₄ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 +
          8 * (m_plus - m_minus) =
          (2 : ℤ_[2]) ^ 2 * (1 + 2 * (k₄ + (m_plus - m_minus))) := by
        rw [hk₄]; ring
      have hu_d : ‖(1 + 2 * (k₄ + (m_plus - m_minus)) : ℤ_[2])‖ = 1 :=
        (dyadic_unit_iff_odd _).mpr ⟨k₄ + (m_plus - m_minus), rfl⟩
      have hder_norm : ‖4 * u₄ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 +
          8 * (m_plus - m_minus)‖ = (1 / 4 : ℝ) := by
        rw [hder_eq, norm_mul, norm_pow, dyadic_norm_two_int, hu_d]; norm_num
      refine ⟨?_, by rw [hder_norm]; norm_num, by rw [hder_norm]; norm_num,
        ⟨3 * u₄, by ring⟩⟩
      calc ‖u₄ * 1 ^ 4 + 0 * 1 ^ 3 + 0 * 1 ^ 2 + (8 * (m_plus - m_minus)) * 1 + u₅‖
          ≤ 1 / 16 := hval_le
        _ ≤ ‖4 * u₄ * 1 ^ 3 + 3 * 0 * 1 ^ 2 + 2 * 0 * 1 + 8 * (m_plus - m_minus)‖ ^ 2 := by
            rw [hder_norm]; norm_num)
    obtain ⟨hv_ne, _, _, _, hv_split⟩ :=
      triple_comb_split_and_nz hNoZero B he₃ he₄ he₅ he₃_nz he₄_nz he₅_nz
        0 (z : ℚ_[2]) 1 (Or.inr (Or.inr one_ne_zero))
    let w_z := (0 : ℚ_[2]) • e₃ + ((z : ℚ_[2]) • e₄ + (1 : ℚ_[2]) • e₅)
    have hs := hv_split 0
    change quarticEval M ((∑ i : Fin 3, (0 : Fin 3 → ℚ_[2]) i • B.vec i) + w_z) = _ at hs
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      zero_pow (by decide : 4 ≠ 0), zero_mul] at hs
    have h0_ev : quarticEval M w_z = 0 := by
      rw [hs, hev₄, hev₅, hcz₄₅_eq]
      have hz8 : z ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₄) + 1 ^ 4 * ((2 : ℤ_[2]) ^ 3 * u₅) +
          z * 1 ^ 3 * cz₄₅ = 0 := by
        rw [hcz₄₅_16]
        have hzz : u₄ * z ^ 4 + (8 * (m_plus - m_minus)) * z + u₅ = 0 := by
          linear_combination hz
        linear_combination 8 * hzz + 8 * z * h2c'
      have hq := congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) hz8
      rw [PadicInt.coe_zero] at hq
      push_cast at hq ⊢
      have h2coe : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by norm_cast
      rw [h2coe] at hq ⊢
      linear_combination hq
    exact hNoZero _ hv_ne h0_ev
  · have hc₄₅_norm : ‖c₄₅‖ = 1 := (dyadic_unit_iff_odd c₄₅).mpr ⟨kc₄₅, hkc₄₅⟩
    have hc₄₅_eq : cubicEval (quarticCubic M e₄) e₅ = ((8 * c₄₅ : ℤ_[2]) : ℚ_[2]) := by
      rw [hcz₄₅_eq, hcz₄₅_8]
    obtain ⟨d₃₄, hd₃₄, hc₃₄ | hc₃₄⟩ :=
      pin_cubic_against_level3_eq hNoZero B hB0 hB1 hB2 hu₃ hu₄ he₃ he₄ hev₃ hev₄
    · obtain ⟨d₃₅, hd₃₅, hc₃₅ | hc₃₅⟩ :=
        pin_cubic_against_level3_eq hNoZero B hB0 hB1 hB2 hu₃ hu₅ he₃ he₅_in4 hev₃ hev₅
      · exact false_of_both_cubic_val_three hNoZero B hB0 hB1 hB2 (by decide) (by decide)
          hu₃ hu₄ hu₅ hd₃₄ hd₃₅ he₃ he₄ he₅ hev₃ hev₄ hev₅ hc₃₄ hc₃₅
      · exact false_of_c35_32_c45_odd hNoZero B hB0 hB1 hB2 hu₃ hu₄ hu₅ hc₄₅_norm
          he₃ he₄ he₅ hev₃ hev₄ hev₅ hc₃₄ hc₃₅ hc₄₅_eq
    · obtain ⟨d₃₅, hd₃₅, hc₃₅ | hc₃₅⟩ :=
        pin_cubic_against_level3_eq hNoZero B hB0 hB1 hB2 hu₃ hu₅ he₃ he₅_in4 hev₃ hev₅
      · exact false_of_c34_32_c35_8_c45_odd hNoZero B hB0 hB1 hB2
          hu₃ hu₄ hu₅ hd₃₄ hd₃₅ hc₄₅_norm he₃ he₄ he₅ hev₃ hev₄ hev₅ hc₃₄ hc₃₅ hc₄₅_eq
      · have hc₃₄' : cubicEval (quarticCubic M e₃) e₄ =
            ((8 * (4 * d₃₄) : ℤ_[2]) : ℚ_[2]) := by
          rw [hc₃₄]
          exact congr_arg (fun t : ℤ_[2] => (t : ℚ_[2])) (by ring)
        exact false_of_c35_32_c45_odd hNoZero B hB0 hB1 hB2 hu₃ hu₄ hu₅ hc₄₅_norm
          he₃ he₄ he₅ hev₃ hev₄ hev₅ hc₃₄' hc₃₅ hc₄₅_eq

/-- **Stage 2B Main Elimination Theorem**:
under `2653 < n` and `hNoZero`, no normalized completely orthogonal quadruple
`T₄ : NormOrthTuple M 4` of exact levels `(0, 1, 2, 3)` can exist (`dyadicCQLBound 3 15 35 = 2216 ≤ 2653`). -/
theorem false_of_tuple_0123 {n : ℕ} (hn : 2653 < n)
    {M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2])}
    (hNoZero : ∀ x : Fin n → ℚ_[2], x ≠ 0 → quarticEval M x ≠ 0)
    (T₄ : NormOrthTuple M 4)
    (hT0 : T₄.lvl 0 = 0) (hT1 : T₄.lvl 1 = 1) (hT2 : T₄.lvl 2 = 2) (hT3 : T₄.lvl 3 = 3) :
    False := by
  let V := Fin n → ℚ_[2]
  let f3 : Fin 3 → Fin 4 := fun i => ⟨i.1, by omega⟩
  have hf3 : Function.Injective f3 := fun i j h => Fin.ext (congr_arg (@Fin.val 4) h)
  let B : NormOrthTuple M 3 := T₄.reindex f3 hf3
  have hB0 : B.lvl 0 = 0 := hT0
  have hB1 : B.lvl 1 = 1 := hT1
  have hB2 : B.lvl 2 = 2 := hT2
  let C : Fin 3 → TrilinearForm ℚ_[2] V := fun i => quarticCubic M (B.vec i)
  let Q₃ := sortedQuadList M B.vec
  let L₃ := sortedLinList M B.vec
  let e₃ : V := T₄.vec 3
  let u₃ : ℤ_[2] := T₄.unit 3
  have hu₃ : ‖u₃‖ = 1 := T₄.unit_norm 3
  have hev₃ : quarticEval M e₃ = (((2 : ℤ_[2]) ^ 3 * u₃ : ℤ_[2]) : ℚ_[2]) := by
    have h := T₄.eval_eq 3
    rwa [hT3] at h
  have he₃ : InCQLSubspace C Q₃ L₃ e₃ := by
    refine ⟨fun i => T₄.orth.cub (f3 i) 3 i.2, fun q hq => ?_, fun φ hφ => ?_⟩
    · simp only [Q₃, sortedQuadList, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq, true_and] at hq
      rcases hq with ⟨i, j, hij, rfl⟩
      exact T₄.orth.quad (f3 i) (f3 j) 3 hij j.2
    · simp only [L₃, sortedLinList, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq, true_and] at hφ
      rcases hφ with ⟨i, j, hij, m, hjm, rfl⟩
      exact T₄.orth.lin (f3 i) (f3 j) (f3 m) 3 hij hjm m.2
  let Q₄ := extQuad M C Q₃ e₃
  let L₄ := extLin M C Q₃ L₃ e₃
  have hQ₄_len : Q₄.length = 10 := by
    rw [extQuad_length, sortedQuadList_length]; decide
  have hL₄_len : L₄.length = 20 := by
    rw [extLin_length, sortedLinList_length, sortedQuadList_length]; decide
  -- Choose `(e₄, l₄, u₄)` of minimal normalized level `l₄ < 4` in `InCQLSubspace C Q₄ L₄`:
  obtain ⟨e₄, l₄, u₄, he₄, hl₄, hu₄, hev₄, hmin₄⟩ :
      ∃ (e₄ : V) (l₄ : ℕ) (u₄ : ℤ_[2]),
        InCQLSubspace C Q₄ L₄ e₄ ∧ l₄ < 4 ∧ ‖u₄‖ = 1 ∧
        quarticEval M e₄ = (((2 : ℤ_[2]) ^ l₄ * u₄ : ℤ_[2]) : ℚ_[2]) ∧
        (∀ l' < l₄, ¬ HasNormLevel M C Q₄ L₄ l') := by
    by_cases h0 : HasNormLevel M C Q₄ L₄ 0
    · rcases h0 with ⟨v, uv, hv, huv, hev⟩
      exact ⟨v, 0, uv, hv, by decide, huv, hev, fun l' hl' => by omega⟩
    · by_cases h1 : HasNormLevel M C Q₄ L₄ 1
      · rcases h1 with ⟨v, uv, hv, huv, hev⟩
        refine ⟨v, 1, uv, hv, by decide, huv, hev, fun l' hl' => ?_⟩
        have : l' = 0 := by omega
        subst this; exact h0
      · by_cases h2 : HasNormLevel M C Q₄ L₄ 2
        · rcases h2 with ⟨v, uv, hv, huv, hev⟩
          refine ⟨v, 2, uv, hv, by decide, huv, hev, fun l' hl' => ?_⟩
          have : l' = 0 ∨ l' = 1 := by omega
          rcases this with rfl | rfl
          · exact h0
          · exact h1
        · obtain ⟨v, l, uv, _, hv, hl, huv, hev⟩ :=
            exists_norm_inCQLSubspace hn M hNoZero C Q₄ L₄ (Or.inr (Or.inl ⟨hQ₄_len, hL₄_len⟩))
          have hl3 : l = 3 := by
            have hc : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
            rcases hc with rfl | rfl | rfl | h3
            · exact False.elim (h0 ⟨v, uv, hv, huv, hev⟩)
            · exact False.elim (h1 ⟨v, uv, hv, huv, hev⟩)
            · exact False.elim (h2 ⟨v, uv, hv, huv, hev⟩)
            · exact h3
          subst hl3
          refine ⟨v, 3, uv, hv, by decide, huv, hev, fun l' hl' => ?_⟩
          have hc : l' = 0 ∨ l' = 1 ∨ l' = 2 := by omega
          rcases hc with rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact h2
  -- Adjoin `e₄` at cost `(3, 15, 35)` (`dyadicCQLBound 3 15 35 = 2216 ≤ 2653 < n`):
  let Q₅' := extQuad5 M C Q₄ e₃ e₄
  let L₅' := extLin5 M C Q₄ L₄ e₃ e₄
  have hQ₅_len : Q₅'.length = 15 := by
    simp [Q₅', extQuad5, extQuad_length, hQ₄_len]
  have hL₅_len : L₅'.length = 35 := by
    simp [L₅', extLin5, extLin_length, hQ₄_len, hL₄_len]
  have hbound5 : dyadicCQLBound 3 Q₅'.length L₅'.length ≤ 2653 := by
    rw [hQ₅_len, hL₅_len]; decide
  obtain ⟨v₅_raw, hv₅0, hv₅C, hv₅Q_idx, hv₅L⟩ :=
    cubicQuadLinBound_improved_padic_two 3 Q₅'.length L₅'.length
      (lt_of_le_of_lt hbound5 hn) C (fun q => Q₅'.get q) L₅' (le_refl _)
  have hv₅_in : InCQLSubspace C Q₅' L₅' v₅_raw := by
    refine ⟨hv₅C, fun q hq => ?_, hv₅L⟩
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hq
    have h0 := hv₅Q_idx idx
    rwa [hidx] at h0
  obtain ⟨q_exp5, l₅, u₅, hl₅, hu₅, _, hev₅⟩ :=
    quartic_level_normalize M (hNoZero v₅_raw hv₅0)
  let e₅ : V := ((2 : ℚ_[2]) ^ (-q_exp5)) • v₅_raw
  have he₅ : InCQLSubspace C Q₅' L₅' e₅ := inCQLSubspace_smul hv₅_in _
  have he₅_4 : InCQLSubspace C (extQuad M C Q₄ e₄) (extLin M C Q₄ L₄ e₄) e₅ :=
    inCQLSubspace_mono (fun _ hq => List.mem_append_left _ hq)
      (fun _ hφ => List.mem_append_left _ hφ) he₅
  have he₅_in4 : InCQLSubspace C Q₄ L₄ e₅ :=
    inCQLSubspace_mono (sub_extQuad M C Q₄ e₄) (sub_extLin M C Q₄ L₄ e₄) he₅_4
  have hl₄_le_l₅ : l₄ ≤ l₅ := by
    by_contra hlt
    exact hmin₄ l₅ (by omega) ⟨e₅, u₅, he₅_in4, hu₅, hev₅⟩
  -- Eliminate all `0 ≤ l₄ ≤ l₅ < 4`:
  by_cases hl₅_lt3 : l₅ < 3
  · have hl₄_lt3 : l₄ < 3 := lt_of_le_of_lt hl₄_le_l₅ hl₅_lt3
    obtain ⟨d₃₄, hd₃₄, hc₃₄⟩ :=
      pin_cubic_against_level3_lt hNoZero B hB0 hB1 hB2 hl₄_lt3 hu₃ hu₄ he₃ he₄ hev₃ hev₄
    obtain ⟨d₃₅, hd₃₅, hc₃₅⟩ :=
      pin_cubic_against_level3_lt hNoZero B hB0 hB1 hB2 hl₅_lt3 hu₃ hu₅ he₃ he₅_in4 hev₃ hev₅
    exact false_of_both_cubic_val_three hNoZero B hB0 hB1 hB2 hl₄ hl₅ hu₃ hu₄ hu₅ hd₃₄ hd₃₅
      he₃ he₄ he₅ hev₃ hev₄ hev₅ hc₃₄ hc₃₅
  · have hl₅_eq3 : l₅ = 3 := by omega
    have hev₅' : quarticEval M e₅ = (((2 : ℤ_[2]) ^ 3 * u₅ : ℤ_[2]) : ℚ_[2]) := by
      rwa [hl₅_eq3] at hev₅
    by_cases hl₄_lt3 : l₄ < 3
    · exact false_of_branchB hNoZero B hB0 hB1 hB2 hl₄_lt3 hu₃ hu₄ hu₅ he₃ he₄ he₅ hev₃ hev₄ hev₅'
    · have hl₄_eq3 : l₄ = 3 := by omega
      have hev₄' : quarticEval M e₄ = (((2 : ℤ_[2]) ^ 3 * u₄ : ℤ_[2]) : ℚ_[2]) := by
        rwa [hl₄_eq3] at hev₄
      have hmin₄' : ∀ l' < 3, ¬ HasNormLevel M C Q₄ L₄ l' := by
        rwa [hl₄_eq3] at hmin₄
      exact false_of_branchC hNoZero B hB0 hB1 hB2 hu₃ hu₄ hu₅ he₃ he₄ he₅ hmin₄' hev₃ hev₄' hev₅'

end Stage2BFourLevels

section MainTheorem

/-- **Quadrilinear Dyadic Quartic Artin Bound (`v₄(2) ≤ 2653`)**:
every quadrilinear form `M` on `Fin n → ℚ_[2]` in `n > 2653` variables admits a nontrivial
vector `x ≠ 0` with `quarticEval M x = 0`. -/
theorem quarticEval_zero_exists_padic_two {n : ℕ} (hn : 2653 < n)
    (M : QuadrilinearForm ℚ_[2] (Fin n → ℚ_[2])) :
    ∃ x : Fin n → ℚ_[2], x ≠ 0 ∧ quarticEval M x = 0 := by
  by_contra hNo
  have hNoZero : ∀ x : Fin n → ℚ_[2], x ≠ 0 → quarticEval M x ≠ 0 :=
    fun x hx h0 => hNo ⟨x, hx, h0⟩
  obtain ⟨r, _, B, hB0, hB1, hB2⟩ := exists_base_triple_012 hn M hNoZero
  have hNoZero_r := hNoZero_smul_pow hNoZero r
  obtain ⟨T₄, h0, h1, h2, h3⟩ := exists_tuple_0123_of_base012 hn hNoZero_r B hB0 hB1 hB2
  exact false_of_tuple_0123 hn hNoZero_r T₄ h0 h1 h2 h3

/-- **Improved Dyadic Quartic Artin Bound (`v₄(2) ≤ 2653`)**:
every homogeneous quartic polynomial `F : MvPolynomial (Fin n) ℚ_[2]` (`F.IsHomogeneous 4`)
in `n > 2653` variables over the 2-adic rationals `ℚ_[2]` admits a nontrivial zero `x ≠ 0`
with `MvPolynomial.eval x F = 0`. -/
theorem dyadic_quartic_artin_bound_aux {n : ℕ} (hn : 2653 < n)
    (F : MvPolynomial (Fin n) ℚ_[2]) (hF : F.IsHomogeneous 4) :
    ∃ x : Fin n → ℚ_[2], x ≠ 0 ∧ MvPolynomial.eval x F = 0 := by
  obtain ⟨M, hM⟩ := exists_quadrilinear_of_isHomogeneous_four F hF
  obtain ⟨x, hx0, hxM⟩ := quarticEval_zero_exists_padic_two hn M
  exact ⟨x, hx0, (hM x).trans hxM⟩

end MainTheorem

end TruthMines.Results.PadicQuarticArtinBounds
