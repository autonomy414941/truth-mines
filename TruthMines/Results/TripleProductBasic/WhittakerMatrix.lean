/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MatrixSupport
public import TruthMines.Results.TripleProductBasic.Statement.Quotient
import Mathlib.Tactic.FinCases

/-!
# The full Whittaker kernel and its restriction to a shell
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Whittaker evaluation on the full matrix representative

The three diagonal entries encode the column, the second row and
the product of the Fourier and fiber coordinates. No choice of
root lengths or unit parts is implicit.
-/

section

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

public lemma two_roots {χ : Scale v} {W : FinitePlaceGL 3 v → ℂ}
    (hw : IsSphericalWhittaker v (conductorScaledCharacter v χ.val) W)
    (u : Upper v) (g : FinitePlaceGL 3 v) :
    W (u.val * g) = phase v χ (u.val.val 0 1 + u.val.val 1 2) * W g := by
  let u' : ↥(Intertwining.inversionUnipotent (LocalField v) (Fin.revPerm (n := 3))) :=
    ⟨u.val,by rw [Whittaker.Exhaustion.longestInversion_eq_upperUnipotent]; exact u.property⟩
  have he : simpleRootPairs 3 = {(0,1),(1,2)} := by decide
  have hs : simpleRootSum u' = u.val.val 0 1 + u.val.val 1 2 := by
    rw [simpleRootSum,he,sum_insert (by decide),sum_singleton]
  have hh := hw.left u' g
  change W (u.val * g) = phase v χ (simpleRootSum u') * W g at hh
  rwa [hs] at hh

private lemma twisted_diagonal (x : Base) (i : B) (p : ℤ) (z w : Angular v) :
    ∃ k : ↥(finitePlaceIntegralSubgroup 3 v),
      twist v (x.T i) (x.κ i) p z w * iwasawaDiagonal v (x.diagonal i) =
        iwasawaDiagonal v (x.orders p i) * k.val := by
  let t : B → (LocalField v)ˣ := ![1,1,(z.val * w.val)⁻¹]
  have ht : Gn.diag t ∈ finitePlaceIntegralSubgroup 3 v := by
    apply compact_diagonal
    intro j
    fin_cases j
    · exact norm_one
    · exact norm_one
    · exact (Place.mem_subgroup_fin v _).mp
        ((Place.fin v).subgroup.inv_mem ((Place.fin v).subgroup.mul_mem z.property w.property))
  refine ⟨⟨Gn.diag t,ht⟩,?_⟩
  change Gn.diag _ * Gn.diag _ = Gn.diag _ * Gn.diag t
  rw [← map_mul,← map_mul]
  congr 1
  funext j
  fin_cases j
  · change v.uniformizer ^ (x.T i : ℤ) * v.uniformizer ^ (-((x.a i : ℤ) + x.b i)) =
      v.uniformizer ^ ((x.T i : ℤ) - x.a i - x.b i) * 1
    rw [← zpow_add,mul_one]
    congr 1
    ring
  · change 1 * v.uniformizer ^ (x.a i : ℤ) = v.uniformizer ^ (x.a i : ℤ) * 1
    rw [one_mul,mul_one]
  · change (v.uniformizer ^ p * z.val * (v.uniformizer ^ (x.κ i : ℤ) * w.val))⁻¹ *
      v.uniformizer ^ (x.b i : ℤ) = v.uniformizer ^ ((x.b i : ℤ) - p - x.κ i) *
        (z.val * w.val)⁻¹
    simp only [mul_inv_rev,zpow_sub]
    ac_rfl

public lemma whittaker_matrix {χ : Scale v} {W : FinitePlaceGL 3 v → ℂ}
    (hw : IsSphericalWhittaker v (conductorScaledCharacter v χ.val) W)
    (x : Base) (i : B) (p : ℤ) (z w : Angular v) (u : Upper v)
    (k : ↥(finitePlaceIntegralSubgroup 3 v)) :
    W (twist v (x.T i) (x.κ i) p z w * (u.val * iwasawaDiagonal v (x.diagonal i) * k.val)) =
      phase v χ (power v (x.T i) * u.val.val 0 1 +
        entry v p z * entry v (x.κ i) w * u.val.val 1 2) *
      W (iwasawaDiagonal v (x.orders p i)) := by
  let t := twistUnits v (x.T i) (x.κ i) p z w
  let a := Upper.conjugate t u
  have he : twist v (x.T i) (x.κ i) p z w * u.val =
      a.val * twist v (x.T i) (x.κ i) p z w := (Upper.conjugate_mul t u).symm
  obtain ⟨k',hk⟩ := twisted_diagonal x i p z w
  rw [← mul_assoc,hw.right,← mul_assoc,he,mul_assoc,hk,two_roots hw,hw.right]
  have hu : a.val.val 0 1 = power v (x.T i) * u.val.val 0 1 := by
    rw [Upper.conjugate_val]
    change _ * _ * (1 : LocalField v)⁻¹ = _
    rw [inv_one,mul_one]
    rfl
  have hy : a.val.val 1 2 = entry v p z * entry v (x.κ i) w * u.val.val 1 2 := by
    rw [Upper.conjugate_val]
    change (1 : LocalField v) * _ *
      ((v.uniformizer ^ p * z.val * (v.uniformizer ^ (x.κ i : ℤ) * w.val))⁻¹).val⁻¹ = _
    rw [Units.val_inv_eq_inv_val,inv_inv,one_mul,mul_comm]
    rfl
  rw [hu,hy]

end

/-!
## Cancellation on a matrix orbit

Before integration the product of the three Whittaker functions
cancels the top radical character. All dependence on the remaining
root is through an additive translation.
-/

section

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

@[expose] public def rows (y : Triple v) (u : Uppers v) : Uppers v :=
  fun i => Upper.translate (y i) * u i

public lemma last_rows (y : Triple v) (u : Uppers v) : lastRoot (rows y u) = y + lastRoot u := by
  funext i
  rw [lastRoot,rows,Upper.second,Upper.translate_second]
  rfl

public lemma translate_tuple (y : Triple v) (u : Uppers v) (m : Exponents) (k : CompactFactors v) :
    translateRows v y (matrixTuple u m k) = matrixTuple (rows y u) m k := by
  funext i
  simp only [translateRows,matrixTuple,rows,Subgroup.coe_mul,mul_assoc]
  rfl

@[expose] public def prefactor (P : Parameters) (α : Satake) (W : Functions v) (x : Base)
    (p : ℤ) : ℂ :=
  P.X ^ p *
    ∏ i, P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i *
      (q v ^ ((x.T i : ℤ) + p + x.κ i) * centralMonomial (α i) (-(x.T i : ℤ)) *
        W i (iwasawaDiagonal v (x.orders p i)))

variable {χ : Scale v} {f : Section v} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ f F) (hw : unramified v χ α W)

private lemma total_phase (χ : Scale v) (x : Base) (p : ℤ) (z : Angular v) (w : Angles v)
    (d : LocalField v) (u : Uppers v) :
    (∏ i, phase v χ (power v (x.T i) * (u i).val.val 0 1 +
        entry v p z * entry v (x.κ i) (w i) * (u i).val.val 1 2)) *
      charge v χ x.T u * phase v χ (entry v p z * d) =
        oscillator v χ x p z w (lastRoot u) d := by
  rw [← phase_sum,charge,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,oscillator]
  congr 1
  simp only [sum_add_distrib,joint,fiber,lastRoot,mul_add,mul_sum,← mul_assoc]
  abel

include h in
public lemma Lifts.kernel_zero (P : Parameters) (α : Satake) (W : Functions v)
    (t : Shell) (u : Uppers v) (m : Exponents) (k : CompactFactors v)
    (hm : (Base.read t.T t.κ m).diagonal ≠ m) :
    kernel v χ F P α W t (matrixTuple u m k) = 0 := by
  funext a
  rw [kernel]
  rw [translate_tuple,h,value,ite_eq_right hm,zero_mul,mul_zero,Pi.zero_apply]

include h hw in
public lemma Lifts.kernel_value (P : Parameters)
    (x : Base) (p : ℤ) (u : Uppers v) (k : CompactFactors v) (a : Variables v) :
    kernel v χ F P α W ⟨x.T,x.κ,p⟩ (matrixTuple u x.diagonal k) a =
      prefactor P α W x p * (f x a.2.1 (a.2.2.1 + lastRoot u) a.2.2.2 *
        oscillator v χ x p a.1 a.2.1 (a.2.2.1 + lastRoot u) a.2.2.2) := by
  rw [kernel]
  dsimp only
  rw [translate_tuple,h.at_point,← last_rows]
  let r := rows a.2.2.1 u
  let w := a.2.1
  let z := a.1
  have hg (i : B) : P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i *
      (q v ^ ((x.T i : ℤ) + p + x.κ i) * centralMonomial (α i) (-(x.T i : ℤ)) *
        W i (twist v (x.T i) (x.κ i) p z (w i) * matrixTuple r x.diagonal k i)) =
      (P.Y i ^ x.κ i * P.Z (rootQ v) i ^ x.T i *
        (q v ^ ((x.T i : ℤ) + p + x.κ i) * centralMonomial (α i) (-(x.T i : ℤ)) *
          W i (iwasawaDiagonal v (x.orders p i)))) *
        phase v χ (power v (x.T i) * (r i).val.val 0 1 +
          entry v p z * entry v (x.κ i) (w i) * (r i).val.val 1 2) := by
    rw [matrixTuple,whittaker_matrix (hw i).1]
    ac_rfl
  rw [prod_congr rfl fun i _ => hg i]
  rw [prod_mul_distrib,prefactor,← total_phase]
  ac_rfl

end

end TruthMines.Results.TripleProductBasic
