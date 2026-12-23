module

public import TruthMines.HodgeChernLifting.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The marked frame and its primary obstruction

For a covector u on the conjugate tangent space take the two pullbacks
to the square, with coefficients diag(1,−1) and the exchange matrix.
These are genuine degree-one cohomology classes. Their squares are
trace-free and have symmetric mixed block twice the pure tensor of u.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open TorusHodge TorusHodge.Spectral TorusHodgeRiemann
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The antilinear covector with the given coordinates. -/
def cov (u : ι → ℂ) : Space ι →L[ℝ] ℂ :=
  ∑ i, u i • (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i))

theorem cov_apply (u : ι → ℂ) (x : Space ι) :
    cov u x = ∑ i, u i * conj (x i) := by
  simp [cov]

@[simp] theorem cov_axis [DecidableEq ι] (u : ι → ℂ) (i : ι) :
    cov u (axis i) = u i := by
  simp [cov_apply, axis]

theorem cov_I (u : ι → ℂ) (x : Space ι) : cov u (Complex.I • x) = -Complex.I * cov u x := by
  simp only [cov_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable (L : Submodule ℤ (Space ι × Space ι)) [DiscreteTopology L] [IsZLattice ℝ L]

private theorem factor_exists (u : ι → ℂ) (p : Space ι × Space ι →L[ℂ] Space ι) :
    ∃ a : H L 1, ∀ v, rep a ![v] = cov u (p v) := by
  let w := (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℂ (0 : Fin 1))
    ((cov u).comp (p.restrictScalars ℝ))
  have e (v : Space ι × Space ι) : w ![v] = cov u (p v) := rfl
  have h : w ∈ anti _ 1 := (one_anti w).mpr fun v => by rw [e, e, map_smul, cov_I]
  obtain ⟨a,ha⟩ := exists_class (L := L) h
  exact ⟨a,fun v => by rw [ha,e]⟩

theorem frame_exists (u : ι → ℂ) : ∃ m : Mat (H L 1), ∀ v,
    ev m ![v] = !![cov u v.1,cov u v.2; cov u v.2,-cov u v.1] := by
  obtain ⟨a,ha⟩ := factor_exists L u (ContinuousLinearMap.fst ℂ _ _)
  obtain ⟨b,hb⟩ := factor_exists L u (ContinuousLinearMap.snd ℂ _ _)
  refine ⟨!![a,b;b,-a],?_⟩
  intro v
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ev,ha,hb]

def marked (u : ι → ℂ) : Mat (H L 1) := (frame_exists L u).choose

theorem ev_marked (u : ι → ℂ) (v : Space ι × Space ι) :
    ev (marked L u) ![v] = !![cov u v.1,cov u v.2;cov u v.2,-cov u v.1] :=
  (frame_exists L u).choose_spec v

theorem marked_fixed (u : ι → ℂ) : Fixed (marked L u) := by
  intro v
  have he : v = ![v 0] := by funext i; fin_cases i; rfl
  have h (p : Space ι × Space ι → Space ι × Space ι) : p ∘ ![v 0] = ![p (v 0)] :=
    by funext i; fin_cases i; rfl
  rw [he, h, h, ev_marked, ev_marked, ev_marked]
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, reflect, Z, S, J] <;> ring

variable {L}

theorem ev_product (a b : Mat (H L 1)) (v w : Space ι × Space ι) :
    ev (compose a b) ![v,w] = ev a ![v] * ev b ![w] - ev a ![w] * ev b ![v] := by
  have h (a b : H L 1) : rep (k := 2) (cup a b) ![v,w] =
      rep a ![v] * rep b ![w] - rep a ![w] * rep b ![v] := by
    exact (congrArg (fun m : Alt 2 _ => m ![v,w]) (rep_cup a b)).trans (wedge_one_one _ _ _ _)
  ext i j
  simp [ev, compose, Fin.sum_univ_two, Matrix.mul_apply, h]
  ring

theorem fixed_product {a b : Mat (H L 1)} (ha : Fixed a) (hb : Fixed b) :
    Fixed (compose a b) := by
  intro v
  have e : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  have h (p : Space ι × Space ι → Space ι × Space ι) :
      p ∘ ![v 0,v 1] = ![p (v 0),p (v 1)] := by funext i; fin_cases i <;> rfl
  have h' (p : Space ι × Space ι → Space ι × Space ι) (x : Space ι × Space ι) :
      p ∘ ![x] = ![p x] := by funext i; fin_cases i; rfl
  have mul {a b a' b' m : Mat ℂ} (x : a*m = m*a') (y : b*m = m*b') :
      (a*b)*m = m*(a'*b') := by rw [mul_assoc, y, ← mul_assoc, x, mul_assoc]
  have hh (a : Mat (H L 1)) (ha : Fixed a) (x : Space ι × Space ι) :
      ev a ![reflect x] * Z = Z * ev a ![x] ∧
        ev a ![x.swap] * S = S * ev a ![x] ∧
        ev a ![x] * J = J * (-ev a ![x]) := by
    have t := ha ![x]
    simpa [h', neg_eq_iff_eq_neg] using t
  rw [e, h, h, ev_product, ev_product, ev_product]
  constructor
  · rw [sub_mul, mul_sub, mul (hh a ha _).1 (hh b hb _).1, mul (hh a ha _).1 (hh b hb _).1]
  constructor
  · rw [sub_mul, mul_sub, mul (hh a ha _).2.1 (hh b hb _).2.1,
      mul (hh a ha _).2.1 (hh b hb _).2.1]
  · simp only [show (-1:ℂ)^(1+1) = 1 by norm_num, one_smul, sub_mul, mul_sub]
    rw [mul (hh a ha _).2.2 (hh b hb _).2.2, mul (hh a ha _).2.2 (hh b hb _).2.2,
      neg_mul_neg, neg_mul_neg]

variable (L)

/-- The primary obstruction in genuine bidegree (0,2). -/
def obstruction (u : ι → ℂ) : Mat (H L 2) := compose (marked L u) (marked L u)

theorem ev_obstruction (u : ι → ℂ) (v w : Space ι × Space ι) :
    let q := 2 * (cov u v.1 * cov u w.2 - cov u w.1 * cov u v.2)
    ev (obstruction L u) ![v,w] = !![0,q;-q,0] := by
  dsimp only [obstruction]
  rw [ev_product, ev_marked, ev_marked]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem obstruction_fixed (u : ι → ℂ) : Fixed (obstruction L u) :=
  fixed_product (marked_fixed L u) (marked_fixed L u)

theorem obstruction_trace (u : ι → ℂ) : (obstruction L u).trace = 0 := by
  apply rep_ext_two
  intro v w
  have e := congrArg Matrix.trace (ev_obstruction L u v w)
  simpa [ev, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using e

theorem obstruction_block (u : ι → ℂ) (x y : Space ι) :
    block (obstruction L u) x y = 2 * (cov u x * cov u y) := by
  have e := congrArg (fun m : Mat ℂ => m 0 1) (ev_obstruction L u (left x) (right y))
  simpa [block, ev, left, right] using e

end TruthMines.HodgeChernLifting.Torus
