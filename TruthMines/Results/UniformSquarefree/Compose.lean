module

public import TruthMines.Results.UniformSquarefree.Classes

/-! # Multiplying the classes with the Chinese remainder theorem -/

@[expose] public section

open Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

variable {f : ℤ[X]} {a b A B : ℕ}

lemma Classes.mul (ha : Classes f a A) (hb : Classes f b B) (h : a.Coprime b) :
    Classes f (a*b) (A*B) := by
  obtain ⟨ι,_,r,d,hi,hd,he⟩ := ha
  obtain ⟨κ,_,s,e,hj,hg,hf⟩ := hb
  have hc (i j) := (h.coprime_dvd_left (hd i)).coprime_dvd_right (hg j)
  let t (i j) := Nat.chineseRemainder (hc i j) (r i) (s j)
  refine ⟨ι × κ,inferInstance,fun x => (t x.1 x.2).val,fun x => d x.1 * e x.2,
    ?_, fun x => mul_dvd_mul (hd _) (hg _),?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hi hj
  intro n
  have hs : congruence f (a*b) n = congruence f a n * congruence f b n := by
    have hh : a*b ∣ value f n ↔ a ∣ value f n ∧ b ∣ value f n :=
      ⟨fun h' => ⟨(dvd_mul_right ..).trans h',(dvd_mul_left ..).trans h'⟩,
       fun h' => h.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
    simp [congruence,hh,ite_and]
    split_ifs <;> rfl
  rw [hs,he,hf,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hi' := (t i j).property.1
  have hj' := (t i j).property.2
  have h₁ : n ≡ (t i j).val [MOD d i] ↔ n ≡ r i [MOD d i] :=
    ⟨fun hh => hh.trans hi',fun hh => hh.trans hi'.symm⟩
  have h₂ : n ≡ (t i j).val [MOD e j] ↔ n ≡ s j [MOD e j] :=
    ⟨fun hh => hh.trans hj',fun hh => hh.trans hj'.symm⟩
  simp [← Nat.modEq_and_modEq_iff_modEq_mul (hc i j),h₁,h₂,ite_and]
  split_ifs <;> rfl

theorem classes (f : ℤ[X]) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Classes f (m^k) ((f.natDegree + 1)^#m.primeFactors) := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp =>
    cases n with
    | zero =>
      simp only [pow_zero, one_pow, Nat.primeFactors_one, card_empty]
      refine ⟨Unit,inferInstance,fun _ => 0,fun _ => 1,by simp,fun _ => dvd_refl _,?_⟩
      simp [congruence, Nat.modEq_one]
    | succ n =>
      rw [Nat.primeFactors_pow _ (Nat.succ_ne_zero _),hp.primeFactors,card_singleton,
        pow_one,← pow_mul]
      exact prime_classes f hp _
  | coprime a b ha hb h ia ib =>
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [mul_pow,Nat.primeFactors_mul ha'.ne' hb'.ne',
      card_union_of_disjoint h.disjoint_primeFactors,pow_add]
    exact (ia ha').mul (ib hb') (h.pow _ _)

end UniformSquarefree
