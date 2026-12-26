/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Statement
public import TruthMines.Core.FieldTheory.InseparableGeneration
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! A finite imperfection degree supplies a restricted-monomial basis.
Rather than appeal to a non-native p-basis predicate, we construct the
actual basis over the p-th power subfield and iterate its unique
coefficient expansions under Frobenius. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.PureBasis

open Finset Module IntermediateField Polynomial
open scoped Classical

noncomputable section

variable {K : Type} [Field K]

def monomial {r q : ℕ} (a : Fin r → K) (m : Fin r → Fin q) : K :=
  ∏ i, a i ^ (m i).val

private def headTail (r q : ℕ) :
    Fin q × (Fin r → Fin q) ≃ (Fin (r+1) → Fin q) where
  toFun z := Fin.cons z.1 z.2
  invFun x := (x 0,Fin.tail x)
  left_inv z := by cases z; simp
  right_inv x := by
    funext i
    exact Fin.cases (by simp) (fun _ => by simp [Fin.tail]) i

/-- Every extension of exponent one and degree `p^r` has a genuine
restricted monomial basis over its ground field. -/
theorem exists_monomial_basis (p r : ℕ) [Fact p.Prime] [CharP K p]
    (F : Type) [Field F] [Algebra F K]
    (hpow : ∀ x : K, ∃ a : F, x^p=algebraMap F K a)
    (hr : finrank F K=p^r) :
    ∃ (a : Fin r → K) (b : Basis (Fin r → Fin p) F K),
      ∀ m, b m=monomial a m := by
  induction r generalizing F with
  | zero =>
    have h1 : finrank F K=1 := by simpa using hr
    have he := (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp h1
    let e : F ≃ₐ[F] K := AlgEquiv.ofBijective (Algebra.ofId F K) he
    letI : Unique (Fin 0 → Fin p) := uniqueOfSubsingleton (fun i => Fin.elim0 i)
    let b := (Basis.singleton (Fin 0 → Fin p) F).map e.toLinearEquiv
    refine ⟨fun i => Fin.elim0 i,b,fun m => ?_⟩
    simp [b,monomial]
  | succ r ih =>
    letI : FiniteDimensional F K := Module.finite_of_finrank_pos (by
      rw [hr]; exact pow_pos (Fact.out : p.Prime).pos _)
    have hns : ¬Function.Surjective (algebraMap F K) := by
      intro hs
      have h1 := (Algebra.finrank_eq_one_iff_bijective_algebraMap).mpr
        ⟨(algebraMap F K).injective,hs⟩
      have hp : 1<p := (Fact.out : p.Prime).one_lt
      rw [hr] at h1
      exact (Nat.one_lt_pow (Nat.succ_ne_zero _) hp).ne' h1
    obtain ⟨x,hx⟩ : ∃ x : K, ¬∃ y : F, algebraMap F K y=x := not_forall.mp hns
    obtain ⟨c,hc⟩ := hpow x
    have hn (y : F) : y^p≠c := by
      intro hy
      have he : x=algebraMap F K y := (frobenius K p).injective (by
        simp only [frobenius_def,hc,← map_pow,hy])
      exact hx ⟨y,he.symm⟩
    have hvan : aeval x (X^p-C c)=0 := by simp [hc]
    have hmon := monic_X_pow_sub_C c (Fact.out : p.Prime).ne_zero
    have hInt : IsIntegral F x := ⟨_,hmon,hvan⟩
    have hmin : minpoly F x=X^p-C c :=
      (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Fact.out hn)
        hvan hmon).symm
    let L := F⟮x⟯
    have hd : finrank F L=p := by rw [IntermediateField.adjoin.finrank hInt,hmin,natDegree_X_pow_sub_C]
    have hpb : (adjoin.powerBasis hInt).dim=p := by rw [adjoin.powerBasis_dim,hmin,natDegree_X_pow_sub_C]
    let b₀ : Basis (Fin p) F L := (adjoin.powerBasis hInt).basis.reindex (finCongr hpb)
    have hb₀ (j : Fin p) : (algebraMap L K (b₀ j))=x^j.val := by
      simp [b₀,PowerBasis.basis_eq_pow,adjoin.powerBasis_gen]
    have hL : finrank L K=p^r := by
      have hmul : p*finrank L K=p*p^r := by
        simpa only [hd,hr,pow_succ'] using Module.finrank_mul_finrank F L K
      exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hmul
    have hLpow (z : K) : ∃ t : L, z^p=algebraMap L K t := by
      obtain ⟨t,ht⟩ := hpow z
      exact ⟨algebraMap F L t,ht.trans (IsScalarTower.algebraMap_apply F L K t)⟩
    obtain ⟨a,b,hb⟩ := ih L hLpow hL
    let A : Fin (r+1)→ K := Fin.cons x a
    let B := (b₀.smulTower b).reindex (headTail r p)
    refine ⟨A,B,fun m => ?_⟩
    change (b₀.smulTower b).reindex (headTail r p) m=monomial A m
    rw [Basis.reindex_apply,Basis.smulTower_apply,Algebra.smul_def,hb₀,hb,monomial,monomial]
    rw [Fin.prod_univ_succ]
    simp [A,headTail,Fin.tail]

/-- Frobenius sends the ground field bijectively onto its actual power
subfield, with no perfectness assumption. -/
def frobEquiv (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    K ≃+* powerSubfield K p := by
  let f : K →+* powerSubfield K p := (frobenius K p).codRestrict
    (powerSubfield K p).toSubring (fun x => ⟨x,by simp,rfl⟩)
  refine RingEquiv.ofBijective f ⟨f.injective,?_⟩
  intro x
  obtain ⟨a,ha,he⟩ := x.prop
  exact ⟨a,Subtype.ext he⟩

@[simp] theorem frobEquiv_apply_coe (p : ℕ) [Fact p.Prime] [CharP K p] (x : K) :
    ((frobEquiv K p x : powerSubfield K p) : K)=x^p := rfl

/-- Imperfection degree is unchanged by every finite extension. This
follows from the two degree factorizations through the ground field
and the image of the extension under Frobenius. -/
theorem imperfection_degree_extension (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] (p r : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (h : finrank (powerSubfield K p) K=p^r) :
    finrank (powerSubfield L p) L=p^r := by
  let F := powerSubfield K p
  let P := powerSubfield L p
  let eK := frobEquiv K p
  let eL := frobEquiv L p
  let f : F →+* P := eL.toRingHom.comp ((algebraMap K L).comp eK.symm.toRingHom)
  letI : Algebra F P := f.toAlgebra
  letI : IsScalarTower F P L := IsScalarTower.of_algebraMap_eq' (by
    ext x
    change algebraMap K L (x : K) =
      ((eL (algebraMap K L (eK.symm x)) : P) : L)
    rw [frobEquiv_apply_coe,← map_pow]
    congr 1
    exact (congrArg Subtype.val (eK.apply_symm_apply x)).symm)
  have hd : finrank K L=finrank F P := Algebra.finrank_eq_of_equiv_equiv eK eL (by
    ext x
    simp only [RingHom.comp_apply,RingHom.algebraMap_toAlgebra]
    simp [f])
  letI : FiniteDimensional F K := Module.finite_of_finrank_pos (by
    change 0<finrank (powerSubfield K p) K
    rw [h]
    exact pow_pos (Fact.out : p.Prime).pos _)
  letI : FiniteDimensional F L := FiniteDimensional.trans F K L
  letI : FiniteDimensional F P := Module.finite_of_finrank_pos
    (hd ▸ Module.finrank_pos (R:=K) (M:=L))
  letI : FiniteDimensional P L := FiniteDimensional.right F P L
  have h₁ := Module.finrank_mul_finrank F K L
  have h₂ := Module.finrank_mul_finrank F P L
  have he : finrank F K=finrank P L := by
    apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R:=K) (M:=L))
    calc
      finrank F K * finrank K L = finrank F L := h₁
      _ = finrank F P * finrank P L := h₂.symm
      _ = finrank P L * finrank K L := by rw [← hd,mul_comm]
  exact he.symm.trans h

/-- The coefficient expansion of a restricted monomial family, with
the ground coefficients written as actual q-th powers. -/
def expansion {r q : ℕ} (a : Fin r→ K) (c : (Fin r→ Fin q) → K) : K :=
  ∑ m, c m ^ q * monomial a m

theorem exists_p_expansion (p r : ℕ) [Fact p.Prime] [CharP K p]
    (h : finrank (powerSubfield K p) K=p^r) :
    ∃ a : Fin r→ K, Function.Bijective (expansion (q:=p) a) := by
  obtain ⟨a,b,hb⟩ := exists_monomial_basis p r (powerSubfield K p)
    (fun x => ⟨frobEquiv K p x,rfl⟩) h
  let e := frobEquiv K p
  refine ⟨a,?_⟩
  have he : expansion (q:=p) a =
      fun c => b.equivFun.symm (fun m => e (c m)) := by
    funext c
    rw [Basis.equivFun_symm_apply]
    unfold expansion
    apply sum_congr rfl
    intro m _
    rw [Algebra.smul_def,hb]
    change c m ^ p * monomial a m = (↑(frobEquiv K p (c m)):K)*monomial a m
    rw [frobEquiv_apply_coe]
  rw [he]
  exact b.equivFun.symm.bijective.comp (Equiv.piCongrRight fun _ => e.toEquiv).bijective

/-- Split a digit of size `q*p` into a low base-`p` digit and a
high base-`q` digit, simultaneously in every coordinate. -/
def digitEquiv (r p q : ℕ) :
    (Fin r→ Fin p) × (Fin r→ Fin q) ≃ (Fin r→ Fin (q*p)) where
  toFun z i := finProdFinEquiv (z.2 i,z.1 i)
  invFun m := (fun i => (finProdFinEquiv.symm (m i)).2,
    fun i => (finProdFinEquiv.symm (m i)).1)
  left_inv z := by cases z; simp
  right_inv m := by
    funext i
    exact finProdFinEquiv.apply_symm_apply (m i)

theorem digitEquiv_val {r p q : ℕ} (m : Fin r→ Fin p) (n : Fin r→ Fin q) (i : Fin r) :
    ((digitEquiv r p q (m,n)) i).val = (n i).val*p+(m i).val := by
  change (m i).val+p*(n i).val=(n i).val*p+(m i).val
  ac_rfl

private theorem monomial_digits {r p q : ℕ} (a : Fin r→ K)
    (m : Fin r→ Fin p) (n : Fin r→ Fin q) :
    monomial a (digitEquiv r p q (m,n)) =
      monomial a m * monomial a n ^p := by
  simp only [monomial,digitEquiv_val,pow_add,pow_mul,prod_mul_distrib,← Finset.prod_pow]
  ring

private theorem expansion_iterate {r p q : ℕ} [Fact p.Prime] [CharP K p]
    (a : Fin r→ K) (c : (Fin r→ Fin (q*p))→ K) :
    expansion a c =
      expansion (q:=p) a (fun m => expansion (q:=q) a (fun n => c (digitEquiv r p q (m,n)))) := by
  unfold expansion
  rw [← (digitEquiv r p q).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro m _
  rw [← frobenius_def,map_sum]
  simp only [frobenius_def,mul_pow,← pow_mul,sum_mul,monomial_digits]
  apply sum_congr rfl
  intro n _
  ring

/-- Iterating the p-basis expansion gives unique expansions for every
power q=p^e, with exactly the same generators. -/
theorem expansion_pow {r p : ℕ} [Fact p.Prime] [CharP K p]
    (a : Fin r→ K) (h : Function.Bijective (expansion (q:=p) a)) (e : ℕ) :
    Function.Bijective (expansion (q:=p^e) a) := by
  induction e with
  | zero =>
    change Function.Bijective (expansion (q:=1) a)
    letI : Unique (Fin r→ Fin 1) := inferInstance
    have he (c : (Fin r→ Fin 1)→ K) : expansion a c=c default := by
      simp [expansion,monomial,Fin.eq_zero]
    refine ⟨fun c c' hh => funext fun m => ?_,fun y => ⟨fun _ => y,he _⟩⟩
    rw [he c,he c'] at hh
    simpa [Subsingleton.elim m default] using hh
  | succ e ih =>
    rw [pow_succ]
    let E := digitEquiv r p (p^e)
    refine ⟨?_,?_⟩
    · intro c c' hc
      rw [expansion_iterate,expansion_iterate] at hc
      have he := h.1 hc
      funext z
      obtain ⟨⟨m,n⟩,rfl⟩ := E.surjective z
      exact congrFun (ih.1 (congrFun he m)) n
    · intro y
      obtain ⟨b,hb⟩ := h.2 y
      choose c hc using fun m => ih.2 (b m)
      let f (z : Fin r→ Fin (p^e*p)) := c (E.symm z).1 (E.symm z).2
      refine ⟨f,?_⟩
      rw [expansion_iterate]
      simpa [f,E,hc] using hb

end
end TruthMines.Results.SharpInseparableSlice.PureBasis
