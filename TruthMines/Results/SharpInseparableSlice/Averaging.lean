/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Digits
public import TruthMines.Results.SharpInseparableSlice.Volume
import Mathlib.Tactic

/-! Descend one common box through a finite q-root extension by
averaging all the admissible leading-coordinate boxes. No individual
choice can depend on the member of the space of forms. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Averaging

open Finset Module Core.Algebra.SliceRank Leading Common Digits
open TailCoupling FiniteWeights Volume
open scoped Classical

noncomputable section

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [Fintype I]
  {d r q : ℕ} [NeZero d]

private def asDigit (hq : 0<q) (x : Low d r (q-1)) : Fin r→ Fin q :=
  fun j => ⟨(x.val j).val,by have h := (x.val j).isLt; omega⟩

private def lowIndex (hq : 0<q) : Low d r (q-1) ↪ Fin (q^r) where
  toFun x := index r q (asDigit hq x)
  inj' x y he := by
    have h := (index r q).injective he
    apply Subtype.ext
    funext j
    exact Fin.ext (congrArg (fun v : Fin q => v.val) (congrFun h j))

private theorem lowIndex_exponents (hq : 0<q) (X : Good d r (q-1)) (j : Fin r) :
    exponentSum (fun i => lowIndex hq (project X i)) j < q := by
  unfold exponentSum
  have h := X.prop j
  have he (i : Fin d) :
      (digits (r:=r) (q:=q) (lowIndex hq (project X i)) j).val =
        ((X.val i).val j).val := by
    show ((index r q).symm ((index r q) (asDigit hq (project X i))) j).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [he]
  omega

/-- The finite loss inequality with the exact lower-tail cardinality.
It holds for every coefficient space in every order at least three. -/
theorem finite_bound (hd : 3≤ d) (hq : 0<q)
    (a : Fin r→ K) (u : Fin r→ L) (hu : ∀ j,u j^q=algebraMap K L (a j))
    (B : Basis (Fin r→ Fin q) K L) (hB : ∀ z,B z=PureBasis.monomial u z)
    (W : Submodule K ((Fin d→ I)→ K)) :
    (commonRank W : ℝ)*fraction d r (q-1) ≤
      (commonRank (changeSpace L W) : ℝ) := by
  classical
  let b := orderedBasis B
  obtain ⟨U,hU,hcost⟩ := Common.optimal (changeSpace L W)
  obtain ⟨μ,hμ,hmarg⟩ := exists_good (r:=r) (M:=q-1) hd
  let n := Fintype.card (Low d r (q-1))
  have hn : 0<n := Fintype.card_pos
  let f (i : Fin d) (m : Low d r (q-1)) : ℝ :=
    codim (leading b (U i) (lowIndex hq m))
  have hcostX (X : Good d r (q-1)) :
      (commonRank W : ℝ)≤∑ i,f i (project X i) := by
    let k (i : Fin d) := lowIndex hq (project X i)
    obtain ⟨top,htop⟩ := product_leading hq a u hu B hB k (lowIndex_exponents hq X)
    have hV (T : (Fin d→ I)→ K) (hT : T∈W) :
        Vanishes T (fun i => leading b (U i) (k i)) :=
      leading_vanishing b T U
        (hU _ (Submodule.subset_span ⟨T,hT,rfl⟩)) k top htop
    have hc : commonRank W ≤ cost (fun i => leading b (U i) (k i)) :=
      Common.rank_le ⟨_,hV,le_rfl⟩
    have he : (commonRank W:ℝ)≤ (cost (fun i => leading b (U i) (k i)):ℝ) := by
      exact_mod_cast hc
    simpa only [cost,Nat.cast_sum,f,codim,k] using he
  have havg : (commonRank W : ℝ) ≤ ∑ i, (∑ m,f i m)/(n:ℝ) := by
    have hμcost : (∑ X, μ X*(commonRank W : ℝ)) ≤
        ∑ X, μ X * ∑ i,f i (project X i) :=
      sum_le_sum (fun X _ => mul_le_mul_of_nonneg_left (hcostX X) (hμ.1 X))
    rw [← sum_mul,hμ.2,one_mul] at hμcost
    simp_rw [mul_sum] at hμcost
    rw [sum_comm] at hμcost
    refine hμcost.trans_eq ?_
    apply sum_congr rfl
    intro i _
    rw [← sum_push_mul (fun X => project X i) μ (f i),hmarg i]
    simp only [uniform,n,← div_eq_inv_mul,← sum_div]
  have hfc (i : Fin d) : (∑ m,f i m) ≤ (q^r : ℕ) * (codim (U i) : ℝ) := by
    have he := sum_embed_le (lowIndex (d:=d) hq) (fun j => codim (leading b (U i) j))
    rw [codim_sum] at he
    change (∑ m : Low d r (q-1), (codim (leading b (U i) (lowIndex hq m)):ℝ)) ≤ _
    exact_mod_cast he
  have hsum : (commonRank W : ℝ) * n ≤ (q^r:ℕ)*(commonRank (changeSpace L W):ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp
    rw [← sum_div] at havg
    refine havg.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    calc
      (∑ i,∑ m,f i m) ≤ ∑ i,(q^r:ℕ)*(codim (U i):ℝ) :=
        sum_le_sum (fun i _ => hfc i)
      _ = (q^r:ℕ)*((cost U:ℕ):ℝ) := by simp [cost,codim,mul_sum]
      _ ≤ (q^r:ℕ)*(commonRank (changeSpace L W):ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcost) (Nat.cast_nonneg _)
  have hqm : (q-1 : ℕ)+1=q := by omega
  unfold fraction
  have he : ((q-1:ℕ):ℝ)+1=(q:ℝ) := by exact_mod_cast hqm
  rw [he,← Nat.cast_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  simpa [n,mul_comm] using hsum

end
end TruthMines.Results.SharpInseparableSlice.Averaging
