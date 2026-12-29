/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Common
public import TruthMines.Results.SharpInseparableSlice.PureRoots
public import TruthMines.Results.SharpInseparableSlice.TailCoupling
import Mathlib.Tactic

/-! Ordered digit monomials. Integer positional weights make leading
products strict under any decrease of a factor, and reduction of a
power by the ground-field q-th power only decreases that weight. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Digits

open Finset Module PureBasis Leading
open scoped Classical

noncomputable section

def weight {r : ℕ} (q : ℕ) (n : Fin r→ℕ) : ℕ :=
  ∑ j,n j*q^j.val

def index (r q : ℕ) : (Fin r→ Fin q) ≃ Fin (q^r) :=
  match r with
  | 0 =>
    letI : Unique (Fin 0→ Fin q) := uniqueOfSubsingleton (fun i => Fin.elim0 i)
    (Equiv.ofUnique (Fin 0→ Fin q) (Fin 1)).trans (finCongr (pow_zero q).symm)
  | r+1 =>
    let e : (Fin (r+1)→ Fin q) ≃ (Fin q × (Fin r→ Fin q)) :=
      { toFun := fun x => (x 0,Fin.tail x)
        invFun := fun z => Fin.cons z.1 z.2
        left_inv := by intro x; funext i; exact Fin.cases (by simp) (fun j => by simp [Fin.tail]) i
        right_inv := by intro z; cases z; simp }
    e.trans ((Equiv.prodComm _ _).trans
      ((Equiv.prodCongr (index r q) (Equiv.refl _)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ q r).symm))))

theorem index_val {r q : ℕ} (m : Fin r→ Fin q) :
    (index r q m).val=weight q (fun j => (m j).val) := by
  induction r with
  | zero => simp [weight,index]
  | succ r ih =>
    change (m 0).val + q*(index r q (Fin.tail m)).val = _
    rw [ih]
    unfold weight
    rw [Fin.sum_univ_succ]
    simp only [pow_zero,mul_one,Fin.val_zero,Fin.val_succ]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by simp [Fin.tail,pow_succ]; ring)

theorem weight_sum {r d : ℕ} (q : ℕ) (f : Fin d→ Fin r→ℕ) :
    weight q (fun j => ∑ i,f i j) = ∑ i, weight q (f i) := by
  simp only [weight,sum_mul,sum_comm (s := (univ : Finset (Fin r))) (t:=univ)]

theorem weight_mono {r q : ℕ} {f g : Fin r→ℕ} (h : ∀ j,f j≤ g j) :
    weight q f≤ weight q g :=
  sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (h j))

def digits {r q : ℕ} (j : Fin (q^r)) : Fin r→ Fin q :=
  (index r q).symm j

theorem digits_weight {r q : ℕ} (j : Fin (q^r)) :
    weight q (fun i => (digits j i).val)=j.val := by
  rw [← index_val]
  simp [digits]

variable {K L : Type} [Field K] [Field L] [Algebra K L] {r q d : ℕ}

def exponentSum (t : Fin d→ Fin (q^r)) (j : Fin r) : ℕ :=
  ∑ i,(digits (r:=r) (q:=q) (t i) j).val

def modDigits (hq : 0<q) (n : Fin r→ℕ) : Fin r→ Fin q :=
  fun j => ⟨n j%q,Nat.mod_lt _ hq⟩

def orderedBasis (B : Basis (Fin r→ Fin q) K L) : Basis (Fin (q^r)) K L :=
  B.reindex (index r q)

theorem orderedBasis_apply (B : Basis (Fin r→ Fin q) K L) (j : Fin (q^r)) :
    orderedBasis B j=B (digits j) := Basis.reindex_apply _ _ _

theorem exponentWeight (t : Fin d→ Fin (q^r)) :
    weight q (exponentSum t)=∑ i,(t i).val := by
  change weight q (fun j => ∑ i,(digits (t i) j).val)=_
  rw [weight_sum]
  exact sum_congr rfl fun i _ => digits_weight (t i)

theorem product_reduce (hq : 0<q) (a : Fin r→ K) (u : Fin r→ L)
    (hu : ∀ j,u j^q=algebraMap K L (a j))
    (B : Basis (Fin r→ Fin q) K L) (hB : ∀ m,B m=monomial u m)
    (t : Fin d→ Fin (q^r)) :
    (∏ i,orderedBasis B (t i)) =
      (∏ j,a j^(exponentSum t j/q)) • orderedBasis B
        (index r q (modDigits hq (exponentSum t))) := by
  simp only [orderedBasis_apply,hB,monomial,Algebra.smul_def,digits,Equiv.symm_apply_apply,map_prod,map_pow]
  rw [prod_comm]
  simp_rw [prod_pow_eq_pow_sum]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  change u j ^ exponentSum t j =
    (algebraMap K L (a j)) ^ (exponentSum t j / q) * u j ^ (exponentSum t j % q)
  rw [← hu,← pow_mul,← pow_add]
  congr 1
  have h := Nat.mod_add_div (exponentSum t j) q
  omega

/-- With no overflow at the chosen top tuple, any strictly lower
product has zero coefficient in the top product's basis coordinate. -/
theorem product_leading (hq : 0<q) (a : Fin r→ K) (u : Fin r→ L)
    (hu : ∀ j,u j^q=algebraMap K L (a j))
    (B : Basis (Fin r→ Fin q) K L) (hB : ∀ m,B m=monomial u m)
    (k : Fin d→ Fin (q^r)) (hk : ∀ j,exponentSum k j<q) :
    ∃ top : Fin (q^r), ∀ t : Fin d→ Fin (q^r), (∀ i,t i≤ k i) →
      (orderedBasis B).equivFun (∏ i,orderedBasis B (t i)) top =
        if t=k then 1 else 0 := by
  classical
  let z : Fin r→ Fin q := fun j => ⟨exponentSum k j,hk j⟩
  let top := index r q z
  refine ⟨top,fun t ht => ?_⟩
  rw [product_reduce hq a u hu B hB]
  by_cases htk : t=k
  · subst t
    have he : modDigits hq (exponentSum k)=z := by
      funext j
      exact Fin.ext (Nat.mod_eq_of_lt (hk j))
    have hcoeff : (∏ j,a j ^ (exponentSum k j/q))=1 := by
      simp [fun j => Nat.div_eq_of_lt (hk j)]
    rw [if_pos rfl,he,hcoeff,one_smul]
    simp [top,Basis.equivFun_apply]
  · rw [if_neg htk]
    have hlt : (∑ i,(t i).val)<∑ i,(k i).val := by
      obtain ⟨i,hi⟩ : ∃ i,t i≠k i := by
        by_contra! h
        exact htk (funext h)
      have hi' : (t i).val < (k i).val := lt_of_le_of_ne (ht i) (fun he => hi (Fin.ext he))
      exact sum_lt_sum (fun i (_ : i∈(univ : Finset (Fin d))) => ht i)
        ⟨i,mem_univ _,hi'⟩
    have he : index r q (modDigits hq (exponentSum t)) ≠ top := by
      have hle : (index r q (modDigits hq (exponentSum t))).val ≤ (∑ i,(t i).val) := by
        rw [index_val,← exponentWeight t]
        exact weight_mono (fun j => Nat.mod_le _ _)
      have htval : top.val=∑ i,(k i).val := by
        rw [show top=index r q z from rfl,index_val,← exponentWeight k]
      intro he
      rw [he,htval] at hle
      omega
    simp [Basis.equivFun_apply,Finsupp.single_apply,he,Ne.symm he]

end
end TruthMines.Results.SharpInseparableSlice.Digits
