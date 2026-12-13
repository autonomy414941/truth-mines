import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import TruthMines.BucklingPlateRatio.HigherDimMomentSystem
import TruthMines.BucklingPlateRatio.PlanarMomentSoundness

/-!
# Real-Valued Soundness of the $O(n)$-Equivariant Integer SDP-Farkas Certificate Verifier

This module proves that whenever `checkAllCellsNd kind (n : Int) tNum tDen qCell certs = true`
holds (verified in the Lean kernel by `decide +kernel`), every valid real $O(n)$-invariant moment
realization `NormalFormMomentsNd kind n secondEig` satisfies the strict eigenvalue upper bound
`secondEig < (tNum : ℝ) / (tDen : ℝ)`.
-/

set_option autoImplicit false

namespace TruthMines.BucklingPlateRatio

open scoped BigOperators

/-- Real valuation of the 31 $O(n)$-invariant moments of $u \in H^2_0(\Omega)$. -/
structure RealMoments31 where
  m0 : ℝ
  m2 : ℝ
  m4 : ℝ
  ur1 : ℝ
  ur3 : ℝ
  uL0 : ℝ
  uL2 : ℝ
  uH2 : ℝ
  uL4 : ℝ
  uH4 : ℝ
  g0 : ℝ
  d2 : ℝ
  r2 : ℝ
  d4 : ℝ
  r4 : ℝ
  rL1 : ℝ
  gHx1 : ℝ
  rL3 : ℝ
  gHx3 : ℝ
  rH3 : ℝ
  a0 : ℝ
  f0 : ℝ
  a2 : ℝ
  f2 : ℝ
  b2a : ℝ
  b2b : ℝ
  a4 : ℝ
  f4 : ℝ
  b4a : ℝ
  b4b : ℝ
  b4c : ℝ

/-- Evaluate an `AffineForm31` at a real moment vector `v : RealMoments31`. -/
def evalForm31 (v : RealMoments31) (f : AffineForm31) : ℝ :=
  (f.c0 : ℝ) +
  (f.m0 : ℝ) * v.m0 + (f.m2 : ℝ) * v.m2 + (f.m4 : ℝ) * v.m4 +
  (f.ur1 : ℝ) * v.ur1 + (f.ur3 : ℝ) * v.ur3 +
  (f.uL0 : ℝ) * v.uL0 + (f.uL2 : ℝ) * v.uL2 + (f.uH2 : ℝ) * v.uH2 +
  (f.uL4 : ℝ) * v.uL4 + (f.uH4 : ℝ) * v.uH4 +
  (f.g0 : ℝ) * v.g0 + (f.d2 : ℝ) * v.d2 + (f.r2 : ℝ) * v.r2 +
  (f.d4 : ℝ) * v.d4 + (f.r4 : ℝ) * v.r4 +
  (f.rL1 : ℝ) * v.rL1 + (f.gHx1 : ℝ) * v.gHx1 + (f.rL3 : ℝ) * v.rL3 +
  (f.gHx3 : ℝ) * v.gHx3 + (f.rH3 : ℝ) * v.rH3 +
  (f.a0 : ℝ) * v.a0 + (f.f0 : ℝ) * v.f0 + (f.a2 : ℝ) * v.a2 +
  (f.f2 : ℝ) * v.f2 + (f.b2a : ℝ) * v.b2a + (f.b2b : ℝ) * v.b2b +
  (f.a4 : ℝ) * v.a4 + (f.f4 : ℝ) * v.f4 + (f.b4a : ℝ) * v.b4a +
  (f.b4b : ℝ) * v.b4b + (f.b4c : ℝ) * v.b4c

@[simp]
theorem evalForm31_zero (v : RealMoments31) : evalForm31 v AffineForm31.zero = 0 := by
  simp [evalForm31, AffineForm31.zero]

@[simp]
theorem mad_eq (a w b : Int) : AffineForm31.mad a w b = a + w * b := by
  simp [AffineForm31.mad, forceInt_eq]

theorem evalForm31_addScaled (v : RealMoments31) (acc : AffineForm31) (w : Int) (f : AffineForm31) :
    evalForm31 v (acc.addScaled w f) = evalForm31 v acc + (w : ℝ) * evalForm31 v f := by
  unfold AffineForm31.addScaled
  by_cases hw : isZeroInt w = true
  · have hw0 : w = 0 := (isZeroInt_iff w).mp hw
    simp [hw0]
  · have hwf : isZeroInt w = false := Bool.eq_false_iff.mpr hw
    simp only [hwf, Bool.false_eq_true, ↓reduceIte, evalForm31, mad_eq, Int.cast_add, Int.cast_mul]
    ring

theorem evalForm31_of_allMomentsZero (v : RealMoments31) {f : AffineForm31}
    (hz : f.allMomentsZero = true) :
    evalForm31 v f = (f.c0 : ℝ) := by
  unfold AffineForm31.allMomentsZero at hz
  simp only [Bool.and_eq_true, isZeroInt_iff] at hz
  rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm0, hm2⟩, hm4⟩, hur1⟩, hur3⟩, huL0⟩, huL2⟩, huH2⟩,
    huL4⟩, huH4⟩, hg0⟩, hd2⟩, hr2⟩, hd4⟩, hr4⟩, hrL1⟩, hgHx1⟩, hrL3⟩, hgHx3⟩, hrH3⟩, ha0⟩, hf0⟩,
    ha2⟩, hf2⟩, hb2a⟩, hb2b⟩, ha4⟩, hf4⟩, hb4a⟩, hb4b⟩, hb4c⟩
  simp [evalForm31, hm0, hm2, hm4, hur1, hur3, huL0, huL2, huH2, huL4, huH4,
    hg0, hd2, hr2, hd4, hr4, hrL1, hgHx1, hrL3, hgHx3, hrH3,
    ha0, hf0, ha2, hf2, hb2a, hb2b, ha4, hf4, hb4a, hb4b, hb4c]

/-- Evaluate a $2 \times 2$ matrix of `AffineForm31` as a real quadratic form on `Vec2 ℝ`. -/
def quadEval2 (v : RealMoments31) (M : Vec2 (Vec2 AffineForm31)) (c : Vec2 ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, c.get i * c.get j * evalForm31 v ((M.get i).get j)

/-- Evaluate a $6 \times 6$ matrix of `AffineForm31` as a real quadratic form on `Vec6 ℝ`. -/
def quadEval6 (v : RealMoments31) (M : Vec6 (Vec6 AffineForm31)) (c : Vec6 ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, c.get i * c.get j * evalForm31 v ((M.get i).get j)

/-- Normalized ($\lambda_1 = 1$, unit $b$-norm, zero linear center-of-mass) $O(n)$-invariant
real moment system associated with a weak first eigenfunction $u \in H^2_0(\Omega)$. -/
structure NormalFormMomentsNd (kind : ProblemKind) (n : ℕ) (secondEig : ℝ) where
  hn : 2 ≤ n
  mom : RealMoments31
  eq_zero : ∀ f ∈ eqFormsNd kind (n : Int), evalForm31 mom f = 0
  gramS_psd : ∀ c : Vec6 ℝ, 0 ≤ quadEval6 mom gramBlockS c
  gramV_psd : ∀ c : Vec6 ℝ, 0 ≤ quadEval6 mom gramBlockV c
  gramA_psd : ∀ c : Vec2 ℝ, 0 ≤ quadEval2 mom gramBlockA c
  gramNT_psd : ∀ c : Vec6 ℝ, 0 ≤ quadEval6 mom (gramBlockNT (n : Int)) c
  bLin_nonneg : 0 ≤ evalForm31 mom (bLinFormNd kind (n : Int))
  ritz_lin : secondEig * evalForm31 mom (bLinFormNd kind (n : Int)) ≤ evalForm31 mom aLinFormNd
  bRad_orth_nonneg :
    0 ≤ evalForm31 mom (bRadFormNd kind) - (evalForm31 mom (kappaFormNd kind)) ^ 2
  ritz_rad :
    secondEig * (evalForm31 mom (bRadFormNd kind) - (evalForm31 mom (kappaFormNd kind)) ^ 2) ≤
      evalForm31 mom (aRadFormNd (n : Int)) - (evalForm31 mom (kappaFormNd kind)) ^ 2

/-! ### Generic Cholesky + Gershgorin diagonal-dominance trace inner product nonnegativity -/

theorem intAbs_cast_eq_abs (x : Int) : ((intAbs x : Int) : ℝ) = |(x : ℝ)| := by
  unfold intAbs
  by_cases h : x < 0
  · have hr : (x : ℝ) < 0 := by exact_mod_cast h
    simp [h, abs_of_neg hr]
  · have hr : 0 ≤ (x : ℝ) := by
      have h0 : 0 ≤ x := Int.not_lt.mp h
      exact_mod_cast h0
    simp [h, abs_of_nonneg hr]

/-- Elementary basis vector $\delta_{i,\cdot}$ on `Fin k → ℝ`. -/
def basisFin {k : ℕ} (i : Fin k) (m : Fin k) : ℝ :=
  if m = i then 1 else 0

theorem quad_at_basis {k : ℕ} (G : Fin k → Fin k → ℝ) (i : Fin k) :
    (∑ m : Fin k, ∑ n : Fin k, basisFin i m * basisFin i n * G m n) = G i i := by
  simp [basisFin]

theorem quad_at_signed_pair {k : ℕ} (G : Fin k → Fin k → ℝ) {i j : Fin k} (_hij : j ≠ i) (σ : ℝ) :
    (∑ m : Fin k, ∑ n : Fin k,
      (basisFin i m + σ * basisFin j m) * (basisFin i n + σ * basisFin j n) * G m n) =
    G i i + σ ^ 2 * G j j + σ * (G i j + G j i) := by
  have h1 : ∀ m : Fin k,
      (∑ n : Fin k, (basisFin i m + σ * basisFin j m) * (basisFin i n + σ * basisFin j n) * G m n) =
      (basisFin i m + σ * basisFin j m) * (G m i + σ * G m j) := by
    intro m
    have hexp : ∀ n : Fin k,
        (basisFin i m + σ * basisFin j m) * (basisFin i n + σ * basisFin j n) * G m n =
        (basisFin i m + σ * basisFin j m) * (basisFin i n * G m n) +
        (basisFin i m + σ * basisFin j m) * (σ * (basisFin j n * G m n)) := by
      intro n; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [basisFin]
    ring
  simp_rw [h1]
  have hexp2 : ∀ m : Fin k,
      (basisFin i m + σ * basisFin j m) * (G m i + σ * G m j) =
      basisFin i m * (G m i + σ * G m j) + σ * (basisFin j m * (G m i + σ * G m j)) := by
    intro m; ring
  simp_rw [hexp2, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [basisFin]
  ring

/-- Any symmetric matrix $Z$ such that $s Z - L L^T$ ($s > 0$) is diagonally dominant has
nonnegative trace inner product $\sum_{i,j} Z_{ij} G_{ij} \ge 0$ against any matrix $G$ whose
quadratic form is nonnegative on $\mathbb{R}^k$. -/
theorem trace_nonneg_of_diagDom {k : ℕ} {s : ℝ} (hs : 0 < s)
    (Z L G : Fin k → Fin k → ℝ)
    (hSym : ∀ i j : Fin k, Z i j = Z j i)
    (hDom : ∀ i : Fin k,
      (∑ j ∈ Finset.univ.erase i, |s * Z i j - ∑ c : Fin k, L i c * L j c|) ≤
        s * Z i i - ∑ c : Fin k, L i c * L i c)
    (hPSD : ∀ x : Fin k → ℝ, 0 ≤ ∑ i : Fin k, ∑ j : Fin k, x i * x j * G i j) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, Z i j * G i j := by
  let R : Fin k → Fin k → ℝ := fun i j => s * Z i j - ∑ c : Fin k, L i c * L j c
  have hRSym : ∀ i j : Fin k, R i j = R j i := by
    intro i j
    dsimp only [R]
    rw [hSym i j]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  -- Part 1: `<L L^T, G> >= 0`
  have hL_nonneg : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (∑ c : Fin k, L i c * L j c) * G i j := by
    have hswap1 :
        (∑ i : Fin k, ∑ j : Fin k, (∑ c : Fin k, L i c * L j c) * G i j) =
        ∑ i : Fin k, ∑ c : Fin k, ∑ j : Fin k, L i c * L j c * G i j := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    exact Finset.sum_nonneg fun c _ => hPSD (fun i => L i c)
  -- Part 2: `<R, G> >= 0`
  let σ : Fin k → Fin k → ℝ := fun i j => if R i j < 0 then -1 else 1
  have hσ_sq : ∀ i j : Fin k, σ i j ^ 2 = 1 := by
    intro i j; dsimp only [σ]; split_ifs <;> norm_num
  have hσ_abs : ∀ i j : Fin k, |R i j| * σ i j = R i j := by
    intro i j; dsimp only [σ]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have hGii_nonneg : ∀ i : Fin k, 0 ≤ G i i := by
    intro i
    rw [← quad_at_basis G i]
    exact hPSD (basisFin i)
  have hDiag_part :
      0 ≤ ∑ i : Fin k, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * G i i := by
    refine Finset.sum_nonneg fun i _ => ?_
    exact mul_nonneg (sub_nonneg.mpr (hDom i)) (hGii_nonneg i)
  have hPair_part :
      0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        ((1 / 2 : ℝ) * |R i j|) * (G i i + G j j + σ i j * (G i j + G j i)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
    have hij : j ≠ i := (Finset.mem_erase.mp hj).1
    have hq := hPSD (fun m => basisFin i m + σ i j * basisFin j m)
    rw [quad_at_signed_pair G hij (σ i j), hσ_sq i j, one_mul] at hq
    exact mul_nonneg (by positivity) hq
  have hErase_ite : ∀ (i : Fin k) (f : Fin k → ℝ),
      (∑ j ∈ Finset.univ.erase i, f j) = ∑ j : Fin k, (if j = i then 0 else f j) := by
    intro i f
    have h := Finset.add_sum_erase Finset.univ (fun j : Fin k => if j = i then (0 : ℝ) else f j)
      (Finset.mem_univ i)
    simp only [↓reduceIte, zero_add] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hji : j = i
    · exact False.elim ((Finset.mem_erase.mp hj).1 hji)
    · simp [hji]
  -- Simplify `hDiag_part + hPair_part` into `∑ i, ∑ j, R i j * G i j`
  have hOff_swap_Gjj :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |R i j| * G j j) =
      ∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |R i j|) * G i i := by
    simp_rw [hErase_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji, hRSym i j]
  have hOff_swap_Gji :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, R i j * G j i) =
      ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, R i j * G i j := by
    simp_rw [hErase_ite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, hRSym j i]
  have hPair_eq :
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        ((1 / 2 : ℝ) * |R i j|) * (G i i + G j j + σ i j * (G i j + G j i))) =
      (∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |R i j|) * G i i) +
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, R i j * G i j) := by
    have hterm : ∀ i j : Fin k,
        ((1 / 2 : ℝ) * |R i j|) * (G i i + G j j + σ i j * (G i j + G j i)) =
        (1 / 2 : ℝ) * (|R i j| * G i i) + (1 / 2 : ℝ) * (|R i j| * G j j) +
        (1 / 2 : ℝ) * (R i j * G i j) + (1 / 2 : ℝ) * (R i j * G j i) := by
      intro i j
      have habs := hσ_abs i j
      linear_combination ((1 / 2 : ℝ) * (G i j + G j i)) * habs
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hGii_pull :
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, |R i j| * G i i) =
        ∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |R i j|) * G i i := by
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hGii_pull, hOff_swap_Gjj, hOff_swap_Gji]
    ring
  have hR_split :
      (∑ i : Fin k, ∑ j : Fin k, R i j * G i j) =
      (∑ i : Fin k, R i i * G i i) +
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, R i j * G i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.add_sum_erase Finset.univ (fun j => R i j * G i j) (Finset.mem_univ i)).symm
  have hR_nonneg : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, R i j * G i j := by
    have hsum := add_nonneg hDiag_part hPair_part
    rw [hPair_eq] at hsum
    have hcancel :
        (∑ i : Fin k, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * G i i) +
        ((∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |R i j|) * G i i) +
         (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, R i j * G i j)) =
        (∑ i : Fin k, R i i * G i i) +
        (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, R i j * G i j) := by
      have hsub :
          (∑ i : Fin k, (R i i - ∑ j ∈ Finset.univ.erase i, |R i j|) * G i i) =
          (∑ i : Fin k, R i i * G i i) -
          (∑ i : Fin k, (∑ j ∈ Finset.univ.erase i, |R i j|) * G i i) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hsub]; ring
    rw [hcancel, ← hR_split] at hsum
    exact hsum
  -- Combine `L L^T + R = s Z`
  have hsZ :
      s * (∑ i : Fin k, ∑ j : Fin k, Z i j * G i j) =
      (∑ i : Fin k, ∑ j : Fin k, (∑ c : Fin k, L i c * L j c) * G i j) +
      (∑ i : Fin k, ∑ j : Fin k, R i j * G i j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [R]; ring
  have hsZ_nonneg : 0 ≤ s * (∑ i : Fin k, ∑ j : Fin k, Z i j * G i j) := by
    rw [hsZ]; exact add_nonneg hL_nonneg hR_nonneg
  exact nonneg_of_mul_nonneg_right hsZ_nonneg hs

/-! ### Bridging `Vec2` and `Vec6` Boolean checks to `trace_nonneg_of_diagDom` -/

theorem evalForm31_addMat2 (v : RealMoments31) (acc : AffineForm31)
    (Z : Vec2 (Vec2 Int)) (M : Vec2 (Vec2 AffineForm31)) :
    evalForm31 v (addMat2 acc Z M) =
      evalForm31 v acc +
        ∑ i : Fin 2, ∑ j : Fin 2, ((Z.get i).get j : ℝ) * evalForm31 v ((M.get i).get j) := by
  unfold addMat2
  simp only [evalForm31_addScaled, Fin.sum_univ_two, Vec2.get]
  ring

theorem evalForm31_addRow6 (v : RealMoments31) (acc : AffineForm31)
    (zr : Vec6 Int) (mr : Vec6 AffineForm31) :
    evalForm31 v (addRow6 acc zr mr) =
      evalForm31 v acc + ∑ j : Fin 6, (zr.get j : ℝ) * evalForm31 v (mr.get j) := by
  unfold addRow6
  simp only [evalForm31_addScaled, Fin.sum_univ_six, Vec6.get]
  ring

theorem evalForm31_addMat6 (v : RealMoments31) (acc : AffineForm31)
    (Z : Vec6 (Vec6 Int)) (M : Vec6 (Vec6 AffineForm31)) :
    evalForm31 v (addMat6 acc Z M) =
      evalForm31 v acc +
        ∑ i : Fin 6, ∑ j : Fin 6, ((Z.get i).get j : ℝ) * evalForm31 v ((M.get i).get j) := by
  unfold addMat6
  simp only [evalForm31_addRow6, Fin.sum_univ_six, Vec6.get]
  ring

theorem trace_mat2_nonneg (v : RealMoments31) {s : Int} (hs : 0 < s)
    (Z L : Vec2 (Vec2 Int)) (M : Vec2 (Vec2 AffineForm31))
    (hSym : isSym2 Z = true) (hDom : isDiagDom2 s Z L = true)
    (hPSD : ∀ c : Vec2 ℝ, 0 ≤ quadEval2 v M c) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ((Z.get i).get j : ℝ) * evalForm31 v ((M.get i).get j) := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  apply trace_nonneg_of_diagDom hsR
    (fun i j => ((Z.get i).get j : ℝ))
    (fun i j => ((L.get i).get j : ℝ))
    (fun i j => evalForm31 v ((M.get i).get j))
  · intro i j
    unfold isSym2 at hSym
    simp only [decide_eq_true_eq] at hSym
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact_mod_cast hSym
    | ⟨1, _⟩, ⟨0, _⟩ => exact_mod_cast hSym.symm
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · intro i
    unfold isDiagDom2 at hDom
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hDom
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 : ((intAbs (s * Z.e0.e1 - dot2 L.e0 L.e1) : Int) : ℝ) ≤
          ((s * Z.e0.e0 - dot2 L.e0 L.e0 : Int) : ℝ) := by exact_mod_cast hDom.1
      rw [intAbs_cast_eq_abs] at h0
      have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [her, Finset.sum_singleton]
      simpa [Fin.sum_univ_two, Vec2.get, dot2] using h0
    · have h1 : ((intAbs (s * Z.e1.e0 - dot2 L.e1 L.e0) : Int) : ℝ) ≤
          ((s * Z.e1.e1 - dot2 L.e1 L.e1 : Int) : ℝ) := by exact_mod_cast hDom.2
      rw [intAbs_cast_eq_abs] at h1
      have her : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [her, Finset.sum_singleton]
      simpa [Fin.sum_univ_two, Vec2.get, dot2] using h1
  · intro x
    have h := hPSD (Vec2.ofFn x)
    unfold quadEval2 at h
    simpa [Fin.sum_univ_two, Vec2.get, Vec2.ofFn] using h

theorem fin6_list_all_iff (p : Fin 6 → Bool) :
    ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
      ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] : List (Fin 6)).all p = true ↔
    ∀ i : Fin 6, p i = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ ⟨i, hi⟩
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

theorem trace_mat6_nonneg (v : RealMoments31) {s : Int} (hs : 0 < s)
    (Z L : Vec6 (Vec6 Int)) (M : Vec6 (Vec6 AffineForm31))
    (hSym : isSym6 Z = true) (hDom : isDiagDom6 s Z L = true)
    (hPSD : ∀ c : Vec6 ℝ, 0 ≤ quadEval6 v M c) :
    0 ≤ ∑ i : Fin 6, ∑ j : Fin 6, ((Z.get i).get j : ℝ) * evalForm31 v ((M.get i).get j) := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  apply trace_nonneg_of_diagDom hsR
    (fun i j => ((Z.get i).get j : ℝ))
    (fun i j => ((L.get i).get j : ℝ))
    (fun i j => evalForm31 v ((M.get i).get j))
  · intro i j
    unfold isSym6 at hSym
    rw [fin6_list_all_iff] at hSym
    have hi := (fin6_list_all_iff _).mp (hSym i) j
    simp only [decide_eq_true_eq] at hi
    exact_mod_cast hi
  · intro i
    unfold isDiagDom6 at hDom
    have hi := (fin6_list_all_iff _).mp hDom i
    simp only [decide_eq_true_eq] at hi
    have hiR :
        (((List.foldl (fun acc j =>
            if i == j then acc
            else acc + intAbs (s * (Z.get i).get j - dot6 (L.get i) (L.get j))) 0
            ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
              ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] : List (Fin 6)) : Int) : ℝ)) ≤
        ((s * (Z.get i).get i - dot6 (L.get i) (L.get i) : Int) : ℝ) := by
      exact_mod_cast hi
    have hrhs :
        ((s * (Z.get i).get i - dot6 (L.get i) (L.get i) : Int) : ℝ) =
        (s : ℝ) * ((Z.get i).get i : ℝ) - ∑ c : Fin 6, ((L.get i).get c : ℝ) * ((L.get i).get c : ℝ) := by
      simp [Fin.sum_univ_six, Vec6.get, dot6]
    let term : Fin 6 → Int := fun j => intAbs (s * (Z.get i).get j - dot6 (L.get i) (L.get j))
    have hdot : ∀ j : Fin 6,
        |(s : ℝ) * ((Z.get i).get j : ℝ) - ∑ c : Fin 6, ((L.get i).get c : ℝ) * ((L.get j).get c : ℝ)| =
        (term j : ℝ) := by
      intro j
      dsimp only [term]
      rw [intAbs_cast_eq_abs]
      congr 1
      simp [Fin.sum_univ_six, Vec6.get, dot6]
    have hlhs :
        (∑ j ∈ Finset.univ.erase i,
          |(s : ℝ) * ((Z.get i).get j : ℝ) - ∑ c : Fin 6, ((L.get i).get c : ℝ) * ((L.get j).get c : ℝ)|) =
        (((List.foldl (fun acc j =>
            if i == j then acc
            else acc + intAbs (s * (Z.get i).get j - dot6 (L.get i) (L.get j))) 0
            ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
              ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] : List (Fin 6)) : Int) : ℝ)) := by
      simp_rw [hdot]
      have her :
          (∑ j ∈ Finset.univ.erase i, (term j : ℝ)) =
          ∑ j : Fin 6, (if i = j then (0 : ℝ) else (term j : ℝ)) := by
        have h := Finset.add_sum_erase Finset.univ (fun j => if i = j then (0 : ℝ) else (term j : ℝ))
          (Finset.mem_univ i)
        simp only [↓reduceIte, zero_add] at h
        rw [← h]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hij : i = j
        · exact False.elim ((Finset.mem_erase.mp hj).1 hij.symm)
        · simp [hij]
      rw [her, Fin.sum_univ_six]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp [term, List.foldl]
    linarith [hiR, hrhs, hlhs]
  · intro x
    have h := hPSD (Vec6.ofFn x)
    unfold quadEval6 at h
    simpa [Fin.sum_univ_six, Vec6.get, Vec6.ofFn] using h

/-! ### Equality list accumulation and Rayleigh–Ritz cell form nonnegativity -/

theorem evalForm31_addEqList (v : RealMoments31) :
    ∀ (acc : AffineForm31) (ws : List Int) (fs : List AffineForm31) (tot : AffineForm31),
      (∀ f ∈ fs, evalForm31 v f = 0) →
      addEqList acc ws fs = some tot →
      evalForm31 v tot = evalForm31 v acc
  | acc, [], [], tot, _, hEq => by
    simp only [addEqList, Option.some.injEq] at hEq
    rw [← hEq]
  | _, [], _ :: _, _, _, hEq => by simp [addEqList] at hEq
  | _, _ :: _, [], _, _, hEq => by simp [addEqList] at hEq
  | acc, w :: ws, f :: fs, tot, hZero, hEq => by
    simp only [addEqList] at hEq
    have ih := evalForm31_addEqList v (acc.addScaled w f) ws fs tot
      (fun g hg => hZero g (List.mem_cons_of_mem f hg)) hEq
    rw [ih, evalForm31_addScaled, hZero f List.mem_cons_self, mul_zero, add_zero]

theorem evalForm31_ritzLin_nonneg {kind : ProblemKind} {n : ℕ} {secondEig : ℝ}
    (hm : NormalFormMomentsNd kind n secondEig) {tNum tDen : Int}
    (htDen : 0 < tDen) (hGe : ((tNum : ℝ) / (tDen : ℝ)) ≤ secondEig) :
    0 ≤ evalForm31 hm.mom (ritzLinFormNd kind (n : Int) tNum tDen) := by
  unfold ritzLinFormNd
  simp only [evalForm31_addScaled, evalForm31_zero, zero_add, Int.cast_neg]
  have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
  have h1 : ((tNum : ℝ) / (tDen : ℝ)) * evalForm31 hm.mom (bLinFormNd kind (n : Int)) ≤
      secondEig * evalForm31 hm.mom (bLinFormNd kind (n : Int)) :=
    mul_le_mul_of_nonneg_right hGe hm.bLin_nonneg
  have h2 : ((tNum : ℝ) / (tDen : ℝ)) * evalForm31 hm.mom (bLinFormNd kind (n : Int)) ≤
      evalForm31 hm.mom aLinFormNd := le_trans h1 hm.ritz_lin
  have h3 := mul_le_mul_of_nonneg_left h2 htDenR.le
  have hcancel : (tDen : ℝ) * (((tNum : ℝ) / (tDen : ℝ)) *
      evalForm31 hm.mom (bLinFormNd kind (n : Int))) =
      (tNum : ℝ) * evalForm31 hm.mom (bLinFormNd kind (n : Int)) := by
    rw [← mul_assoc, mul_div_cancel₀ _ htDenR.ne']
  linarith [h3, hcancel]

theorem evalForm31_cellLo_nonneg {kind : ProblemKind} (v : RealMoments31)
    {qCell loNum : Int} (hq : 0 < qCell)
    (hLo : (loNum : ℝ) / (qCell : ℝ) ≤ evalForm31 v (kappaFormNd kind)) :
    0 ≤ evalForm31 v (cellLoFormNd kind qCell (some loNum)) := by
  unfold cellLoFormNd
  rw [evalForm31_addScaled]
  have hconst : evalForm31 v { c0 := -loNum } = -(loNum : ℝ) := by simp [evalForm31]
  rw [hconst]
  have hqR : (0 : ℝ) < (qCell : ℝ) := by exact_mod_cast hq
  have h1 := mul_le_mul_of_nonneg_left hLo hqR.le
  rw [mul_div_cancel₀ _ hqR.ne'] at h1
  linarith

theorem evalForm31_cellHi_nonneg {kind : ProblemKind} (v : RealMoments31)
    {qCell hiNum : Int} (hq : 0 < qCell)
    (hHi : evalForm31 v (kappaFormNd kind) ≤ (hiNum : ℝ) / (qCell : ℝ)) :
    0 ≤ evalForm31 v (cellHiFormNd kind qCell (some hiNum)) := by
  unfold cellHiFormNd
  rw [evalForm31_addScaled]
  have hconst : evalForm31 v { c0 := hiNum } = (hiNum : ℝ) := by simp [evalForm31]
  rw [hconst, Int.cast_neg]
  have hqR : (0 : ℝ) < (qCell : ℝ) := by exact_mod_cast hq
  have h1 := mul_le_mul_of_nonneg_left hHi hqR.le
  rw [mul_div_cancel₀ _ hqR.ne'] at h1
  linarith

theorem evalForm31_ritzRad_nonneg {kind : ProblemKind} {n : ℕ} {secondEig : ℝ}
    (hm : NormalFormMomentsNd kind n secondEig)
    {tNum tDen qCell loNum hiNum : Int}
    (htDen : 0 < tDen) (htGt : tDen < tNum) (hq : 0 < qCell)
    (hGe : ((tNum : ℝ) / (tDen : ℝ)) ≤ secondEig)
    (hLo : (loNum : ℝ) / (qCell : ℝ) ≤ evalForm31 hm.mom (kappaFormNd kind))
    (hHi : evalForm31 hm.mom (kappaFormNd kind) ≤ (hiNum : ℝ) / (qCell : ℝ)) :
    0 ≤ evalForm31 hm.mom (ritzRadFormNd kind (n : Int) tNum tDen qCell (some loNum) (some hiNum)) := by
  unfold ritzRadFormNd
  simp only [evalForm31_addScaled]
  set κ : ℝ := evalForm31 hm.mom (kappaFormNd kind)
  set aR : ℝ := evalForm31 hm.mom (aRadFormNd (n : Int))
  set bR : ℝ := evalForm31 hm.mom (bRadFormNd kind)
  have hf0 : evalForm31 hm.mom { c0 := -(tNum - tDen) * loNum * hiNum } =
      -(((tNum : ℝ) - (tDen : ℝ)) * (loNum : ℝ) * (hiNum : ℝ)) := by
    simp [evalForm31]; ring
  rw [hf0]
  push_cast
  have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
  have hdtR : (0 : ℝ) < (tNum : ℝ) - (tDen : ℝ) := by
    have h : (tDen : ℝ) < (tNum : ℝ) := by exact_mod_cast htGt
    linarith
  have hqR : (0 : ℝ) < (qCell : ℝ) := by exact_mod_cast hq
  have h1 : ((tNum : ℝ) / (tDen : ℝ)) * (bR - κ ^ 2) ≤ secondEig * (bR - κ ^ 2) :=
    mul_le_mul_of_nonneg_right hGe hm.bRad_orth_nonneg
  have h2 : ((tNum : ℝ) / (tDen : ℝ)) * (bR - κ ^ 2) ≤ aR - κ ^ 2 :=
    le_trans h1 hm.ritz_rad
  have h3 := mul_le_mul_of_nonneg_left h2 htDenR.le
  have hcanc : (tDen : ℝ) * (((tNum : ℝ) / (tDen : ℝ)) * (bR - κ ^ 2)) =
      (tNum : ℝ) * (bR - κ ^ 2) := by
    rw [← mul_assoc, mul_div_cancel₀ _ htDenR.ne']
  have hRitzCleared : 0 ≤ (tDen : ℝ) * aR - (tNum : ℝ) * bR + ((tNum : ℝ) - (tDen : ℝ)) * κ ^ 2 := by
    linarith [h3, hcanc]
  have hLoCleared : (loNum : ℝ) ≤ (qCell : ℝ) * κ := by
    have h := mul_le_mul_of_nonneg_left hLo hqR.le
    rwa [mul_div_cancel₀ _ hqR.ne'] at h
  have hHiCleared : (qCell : ℝ) * κ ≤ (hiNum : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hHi hqR.le
    rwa [mul_div_cancel₀ _ hqR.ne'] at h
  have hSecant : 0 ≤ ((qCell : ℝ) * κ - (loNum : ℝ)) * ((hiNum : ℝ) - (qCell : ℝ) * κ) :=
    mul_nonneg (sub_nonneg.mpr hLoCleared) (sub_nonneg.mpr hHiCleared)
  have hComb :
      0 ≤ (qCell : ℝ) ^ 2 * ((tDen : ℝ) * aR - (tNum : ℝ) * bR + ((tNum : ℝ) - (tDen : ℝ)) * κ ^ 2) +
          ((tNum : ℝ) - (tDen : ℝ)) * (((qCell : ℝ) * κ - (loNum : ℝ)) * ((hiNum : ℝ) - (qCell : ℝ) * κ)) :=
    add_nonneg (mul_nonneg (sq_nonneg _) hRitzCleared) (mul_nonneg hdtR.le hSecant)
  linarith [hComb]

/-! ### Single-cell refutation, chain induction, and global soundness -/

def inCellNd (qCell : Int) (loOpt hiOpt : Option Int) (κ : ℝ) : Prop :=
  (match loOpt with
   | none => True
   | some lo => (lo : ℝ) / (qCell : ℝ) ≤ κ) ∧
  (match hiOpt with
   | none => True
   | some hi => κ ≤ (hi : ℝ) / (qCell : ℝ))

private theorem if_not_false_eq_true {b c : Bool} (h : (if !b then false else c) = true) :
    b = true ∧ c = true := by
  cases b
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

theorem checkCellNd_refutes {kind : ProblemKind} {n : ℕ} {secondEig : ℝ}
    (hm : NormalFormMomentsNd kind n secondEig)
    {tNum tDen qCell : Int} {c : CellCertNd}
    (htDen : 0 < tDen) (htGt : tDen < tNum) (hq : 0 < qCell)
    (hGe : ((tNum : ℝ) / (tDen : ℝ)) ≤ secondEig)
    (hCheck : checkCellNd kind (n : Int) tNum tDen qCell c = true)
    (hIn : inCellNd qCell c.loNum c.hiNum (evalForm31 hm.mom (kappaFormNd kind))) :
    False := by
  unfold checkCellNd at hCheck
  obtain ⟨_, hCheck⟩ := if_not_false_eq_true hCheck
  obtain ⟨hScale, hCheck⟩ := if_not_false_eq_true hCheck
  obtain ⟨hNu, hCheck⟩ := if_not_false_eq_true hCheck
  obtain ⟨hS, hCheck⟩ := if_not_false_eq_true hCheck
  obtain ⟨hV, hCheck⟩ := if_not_false_eq_true hCheck
  obtain ⟨hA, hCheck⟩ := if_not_false_eq_true hCheck
  obtain ⟨hNT, hCheck⟩ := if_not_false_eq_true hCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hScale hNu hS hV hA hNT
  rcases hNu with ⟨⟨⟨hNuLin, hNuLo⟩, hNuHi⟩, hNuRad⟩
  let acc0 : AffineForm31 :=
    (((((((AffineForm31.zero |> fun acc => addMat6 acc c.zS gramBlockS)
          |> fun acc => addMat6 acc c.zV gramBlockV)
          |> fun acc => addMat2 acc c.zA gramBlockA)
          |> fun acc => addMat6 acc c.zNT (gramBlockNT (n : Int)))
          ).addScaled c.nuLin (ritzLinFormNd kind (n : Int) tNum tDen)
          ).addScaled c.nuLo (cellLoFormNd kind qCell c.loNum)
          ).addScaled c.nuHi (cellHiFormNd kind qCell c.hiNum)
  dsimp only at hCheck
  cases hAdd : addEqList
      (acc0.addScaled c.nuRad (ritzRadFormNd kind (n : Int) tNum tDen qCell c.loNum c.hiNum))
      c.mu (eqFormsNd kind (n : Int)) with
  | none => rw [hAdd] at hCheck; contradiction
  | some tot =>
    rw [hAdd] at hCheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
    rcases hCheck with ⟨hMomZero, hC0Neg⟩
    have hTotEq := evalForm31_addEqList hm.mom _ c.mu (eqFormsNd kind (n : Int)) tot hm.eq_zero hAdd
    have hTotVal : evalForm31 hm.mom tot = (tot.c0 : ℝ) :=
      evalForm31_of_allMomentsZero hm.mom hMomZero
    have hC0NegR : (tot.c0 : ℝ) < 0 := by exact_mod_cast hC0Neg
    have hGS : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6,
        ((c.zS.get i).get j : ℝ) * evalForm31 hm.mom ((gramBlockS.get i).get j) :=
      trace_mat6_nonneg hm.mom hScale c.zS c.lS gramBlockS hS.1 hS.2 hm.gramS_psd
    have hGV : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6,
        ((c.zV.get i).get j : ℝ) * evalForm31 hm.mom ((gramBlockV.get i).get j) :=
      trace_mat6_nonneg hm.mom hScale c.zV c.lV gramBlockV hV.1 hV.2 hm.gramV_psd
    have hGA : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        ((c.zA.get i).get j : ℝ) * evalForm31 hm.mom ((gramBlockA.get i).get j) :=
      trace_mat2_nonneg hm.mom hScale c.zA c.lA gramBlockA hA.1 hA.2 hm.gramA_psd
    have hGNT : 0 ≤ ∑ i : Fin 6, ∑ j : Fin 6,
        ((c.zNT.get i).get j : ℝ) * evalForm31 hm.mom (((gramBlockNT (n : Int)).get i).get j) :=
      trace_mat6_nonneg hm.mom hScale c.zNT c.lNT (gramBlockNT (n : Int)) hNT.1 hNT.2 hm.gramNT_psd
    have hLin : 0 ≤ (c.nuLin : ℝ) * evalForm31 hm.mom (ritzLinFormNd kind (n : Int) tNum tDen) :=
      mul_nonneg (by exact_mod_cast hNuLin) (evalForm31_ritzLin_nonneg hm htDen hGe)
    have hLoTerm : 0 ≤ (c.nuLo : ℝ) * evalForm31 hm.mom (cellLoFormNd kind qCell c.loNum) := by
      cases hlo : c.loNum with
      | none => simp [cellLoFormNd]
      | some lo =>
        have hInLo := hIn.1
        rw [hlo] at hInLo
        exact mul_nonneg (by exact_mod_cast hNuLo) (evalForm31_cellLo_nonneg hm.mom hq hInLo)
    have hHiTerm : 0 ≤ (c.nuHi : ℝ) * evalForm31 hm.mom (cellHiFormNd kind qCell c.hiNum) := by
      cases hhi : c.hiNum with
      | none => simp [cellHiFormNd]
      | some hi =>
        have hInHi := hIn.2
        rw [hhi] at hInHi
        exact mul_nonneg (by exact_mod_cast hNuHi) (evalForm31_cellHi_nonneg hm.mom hq hInHi)
    have hRadTerm : 0 ≤ (c.nuRad : ℝ) *
        evalForm31 hm.mom (ritzRadFormNd kind (n : Int) tNum tDen qCell c.loNum c.hiNum) := by
      cases hlo : c.loNum with
      | none => simp [ritzRadFormNd]
      | some lo =>
        cases hhi : c.hiNum with
        | none => simp [ritzRadFormNd]
        | some hi =>
          have hInLo := hIn.1; rw [hlo] at hInLo
          have hInHi := hIn.2; rw [hhi] at hInHi
          exact mul_nonneg (by exact_mod_cast hNuRad)
            (evalForm31_ritzRad_nonneg hm htDen htGt hq hGe hInLo hInHi)
    dsimp only [acc0] at hTotEq
    simp only [evalForm31_addScaled, evalForm31_addMat6, evalForm31_addMat2, evalForm31_zero,
      zero_add] at hTotEq
    linarith [hTotEq, hTotVal, hC0NegR, hGS, hGV, hGA, hGNT, hLin, hLoTerm, hHiTerm, hRadTerm]

theorem checkChainNd_refutes {kind : ProblemKind} {n : ℕ} {secondEig : ℝ}
    (hm : NormalFormMomentsNd kind n secondEig)
    {tNum tDen qCell : Int}
    (htDen : 0 < tDen) (htGt : tDen < tNum) (hq : 0 < qCell)
    (hGe : ((tNum : ℝ) / (tDen : ℝ)) ≤ secondEig) :
    ∀ (prevHi : Int) (rest : List CellCertNd),
      checkChainNd kind (n : Int) tNum tDen qCell prevHi rest = true →
      (prevHi : ℝ) / (qCell : ℝ) ≤ evalForm31 hm.mom (kappaFormNd kind) →
      False
  | _, [], hChain, _ => by simp [checkChainNd] at hChain
  | prevHi, [last], hChain, hGePrev => by
    unfold checkChainNd at hChain
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hChain
    rcases hChain with ⟨⟨hLoEq, hHiEq⟩, hCell⟩
    exact checkCellNd_refutes hm htDen htGt hq hGe hCell
      ⟨by rw [hLoEq]; exact hGePrev, by rw [hHiEq]; trivial⟩
  | prevHi, mid :: next :: tail, hChain, hGePrev => by
    unfold checkChainNd at hChain
    cases hlo : mid.loNum with
    | none => simp [hlo] at hChain
    | some lo =>
      cases hhi : mid.hiNum with
      | none => simp [hlo, hhi] at hChain
      | some hi =>
        rw [hlo, hhi] at hChain
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hChain
        rcases hChain with ⟨⟨⟨hLoPrev, _⟩, hMidCell⟩, hRestChain⟩
        rcases le_or_gt (evalForm31 hm.mom (kappaFormNd kind)) ((hi : ℝ) / (qCell : ℝ)) with hLeHi | hGtHi
        · exact checkCellNd_refutes hm htDen htGt hq hGe hMidCell
            ⟨by rw [hlo, hLoPrev]; exact hGePrev, by rw [hhi]; exact hLeHi⟩
        · exact checkChainNd_refutes hm htDen htGt hq hGe hi (next :: tail) hRestChain (le_of_lt hGtHi)

theorem checkAllCellsNd_sound {kind : ProblemKind} {n : ℕ} {secondEig : ℝ}
    (hm : NormalFormMomentsNd kind n secondEig)
    {tNum tDen qCell : Int} {certs : List CellCertNd}
    (hValid : checkAllCellsNd kind (n : Int) tNum tDen qCell certs = true) :
    secondEig < (tNum : ℝ) / (tDen : ℝ) := by
  by_contra hNotLt
  have hGe : ((tNum : ℝ) / (tDen : ℝ)) ≤ secondEig := not_lt.mp hNotLt
  cases certs with
  | nil => simp [checkAllCellsNd] at hValid
  | cons first rest =>
    unfold checkAllCellsNd at hValid
    dsimp only at hValid
    cases hlo0 : first.loNum with
    | some _ => simp [hlo0] at hValid
    | none =>
      cases hhi0 : first.hiNum with
      | none => simp [hlo0, hhi0] at hValid
      | some hi0 =>
        rw [hlo0, hhi0] at hValid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨⟨⟨⟨_, htDen⟩, htGt⟩, hq⟩, hFirst, hChain⟩
        rcases le_or_gt (evalForm31 hm.mom (kappaFormNd kind)) ((hi0 : ℝ) / (qCell : ℝ)) with hLe0 | hGt0
        · exact checkCellNd_refutes hm htDen htGt hq hGe hFirst
            ⟨by rw [hlo0]; trivial, by rw [hhi0]; exact hLe0⟩
        · exact checkChainNd_refutes hm htDen htGt hq hGe hi0 rest hChain (le_of_lt hGt0)

end TruthMines.BucklingPlateRatio
