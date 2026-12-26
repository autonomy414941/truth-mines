/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.AdditiveCumulants
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The joint free central limit theorem via cumulants

Nica--Speicher, Lectures on Combinatorics of Free Probability (2006),
Theorem 8.17, pp. 128--129. The limiting cumulants vanish in every order
other than two, which gives the genuine noncrossing Wick formula for
arbitrary joint words.
-/

@[expose] public section
set_option autoImplicit false
open Finset
open scoped BigOperators
noncomputable section
namespace TruthMines.Core.Probability.FreeProbability

variable {A : Type*} [Ring A] [Algebra ℂ A] {ι κ : Type*}

theorem freeCum_sum_family [Fintype κ] (e : κ→ι) (he : Function.Injective e)
    (φ : A→ₗ[ℂ] ℂ) (S : ι→Subalgebra ℂ A) (hV : MixedCumulantsVanish φ S)
    (n : ℕ) (hn : 0<n) (x : Fin n→κ→A) (hx : ∀ a i,x a i∈S (e i)) :
    freeCum φ (fun a : Fin n => ∑ i : κ, x a i) univ =
      ∑ i : κ,freeCum φ (fun a => x a i) univ := by
  classical
  let f := freeCumulantML φ n
  let W (c : Fin n→κ) := freeCum φ (fun a => x a (c a)) univ
  let T : Finset (Fin n→κ) := univ.image (fun i : κ => fun _ : Fin n => i)
  have hzero (c : Fin n→κ) (hc : c∉T) : W c=0 := by
    let a₀ : Fin n := ⟨0,hn⟩
    have hM : Mixed univ (e ∘ c) := by
      by_contra h
      apply hc
      refine mem_image.mpr ⟨c a₀,mem_univ _,?_⟩
      funext a
      apply he
      by_contra hne
      exact h ⟨a₀,mem_univ _,a,mem_univ _,hne⟩
    exact hV n (e ∘ c) (fun a => x a (c a)) hM (fun a => hx a (c a))
  have hconst : Function.Injective (fun i : κ => fun _ : Fin n => i) := by
    intro i j h
    exact congrFun h ⟨0,hn⟩
  have hsum : (∑ c : Fin n→κ,W c)=∑ i : κ,freeCum φ (fun a => x a i) univ := by
    rw [← Finset.sum_subset (show T⊆(univ : Finset (Fin n→κ)) from subset_univ _) (fun c _ hc => hzero c hc)]
    unfold T
    rw [Finset.sum_image hconst.injOn]
  have h := f.map_sum x
  change freeCum φ (fun a : Fin n => ∑ i : κ, x a i) univ=∑ c,W c at h
  exact h.trans hsum

theorem freeCum_scale (φ : A→ₗ[ℂ] ℂ) (n : ℕ) (c : ℂ) (x : Fin n→A) :
    freeCum φ (fun a => c • x a) univ=c^n*freeCum φ x univ := by
  let f := freeCumulantML φ n
  have h := f.map_smul_univ (fun _ => c) x
  change freeCum φ (fun a => c • x a) univ=
    (∏ _ : Fin n,c) • freeCum φ x univ at h
  simpa only [Finset.prod_const,card_univ,Fintype.card_fin,smul_eq_mul] using h


def SameJointMoments (φ : A→ₗ[ℂ] ℂ) (X : ℕ→ι→A) : Prop :=
  ∀ (i n : ℕ) (color : Fin n→ι),
    φ (List.ofFn (fun a => X i (color a))).prod=φ (List.ofFn (fun a => X 0 (color a))).prod

private theorem wordProd_eq_orderEmb {α : Type*} [LinearOrder α] (s : Finset α) (x : α→A) :
    wordProd s x=(List.ofFn (fun a : Fin s.card => x (s.orderEmbOfFin rfl a))).prod := by
  unfold wordProd
  rw [← Finset.listMap_orderEmbOfFin_finRange s rfl,List.map_map,List.ofFn_eq_map]
  rfl

theorem equal_joint_freeCum (φ : A→ₗ[ℂ] ℂ) (X : ℕ→ι→A) (hX : SameJointMoments φ X)
    (i n : ℕ) (color : Fin n→ι) :
    freeCum φ (fun a => X i (color a)) univ=freeCum φ (fun a => X 0 (color a)) univ := by
  unfold freeCum cumulantPart
  apply Finset.sum_congr rfl
  intro P _
  congr 1
  unfold momentPart
  apply Finset.prod_congr rfl
  intro B _
  rw [wordProd_eq_orderEmb B,wordProd_eq_orderEmb B]
  exact hX i B.card (fun a => color (B.orderEmbOfFin rfl a))

open Filter Topology
open scoped Topology

def cltScale (N : ℕ) : ℂ := (Real.sqrt ((N+1:ℕ):ℝ))⁻¹

theorem cltScale_tendsto_zero : Tendsto cltScale atTop (𝓝 0) := by
  have hNat : Tendsto (fun N : ℕ => ((N+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  have hR := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hNat)
  have hC := (Complex.continuous_ofReal.tendsto 0).comp hR
  change Tendsto (fun N : ℕ => ((Real.sqrt ((N+1:ℕ):ℝ))⁻¹:ℝ)) atTop (𝓝 (0:ℝ)) at hR
  unfold cltScale
  simpa [Function.comp_def,Complex.ofReal_inv] using hC

theorem cltScale_factor (N r : ℕ) (hr : 2≤r) :
    (((N+1:ℕ):ℂ))*cltScale N^r=cltScale N^(r-2) := by
  let t : ℂ := (Real.sqrt ((N+1:ℕ):ℝ))
  have ht : t≠0 := by
    dsimp [t]
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by positivity : 0<((N+1:ℕ):ℝ))))
  have hsq : t^2=(((N+1:ℕ):ℂ)) := by
    unfold t
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  have hh : r=2+(r-2) := by omega
  change ((N+1:ℕ):ℂ)*(t⁻¹)^r=(t⁻¹)^(r-2)
  calc
    _ = t^2*(t⁻¹)^(2+(r-2)) := by conv_lhs => rw [← hsq,hh]
    _ = (t*t⁻¹)^2*(t⁻¹)^(r-2) := by rw [pow_add,← mul_assoc,← mul_pow]
    _ = _ := by rw [mul_inv_cancel₀ ht,one_pow,one_mul]

theorem cltScale_high_order (r : ℕ) (hr : 2<r) (c : ℂ) :
    Tendsto (fun N : ℕ => (((N+1:ℕ):ℂ))*cltScale N^r*c) atTop (𝓝 0) := by
  have he (N : ℕ) : (((N+1:ℕ):ℂ))*cltScale N^r*c=cltScale N^(r-2)*c := by
    rw [cltScale_factor N r hr.le]
  simp_rw [he]
  have h := (cltScale_tendsto_zero.pow (r-2)).mul_const c
  simpa only [zero_pow (by omega : r-2≠0),zero_mul] using h


def normalizedSum (X : ℕ→ι→A) (N : ℕ) (label : ι) : A :=
  cltScale N • ∑ i : Fin (N+1),X i.val label

theorem normalizedSum_freeCum (φ : A→ₗ[ℂ] ℂ) (X : ℕ→ι→A)
    (S : ℕ→Subalgebra ℂ A) (hV : MixedCumulantsVanish φ S)
    (hX : ∀ i a,X i a∈S i) (hSame : SameJointMoments φ X)
    (n : ℕ) (hn : 0<n) (color : Fin n→ι) (N : ℕ) :
    freeCum φ (fun a => normalizedSum X N (color a)) univ =
      ((N+1:ℕ):ℂ)*cltScale N^n*freeCum φ (fun a => X 0 (color a)) univ := by
  unfold normalizedSum
  rw [freeCum_scale]
  rw [freeCum_sum_family (fun i : Fin (N+1)=>i.val) Fin.val_injective φ S hV n hn
    (fun a i=>X i.val (color a)) (fun a i=>hX i.val (color a))]
  simp_rw [equal_joint_freeCum φ X hSame]
  rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem normalized_word_formula {α : Type*} [LinearOrder α] (s : Finset α) (hs : s.Nonempty)
    (φ : A→ₗ[ℂ] ℂ) (X : ℕ→ι→A) (S : ℕ→Subalgebra ℂ A) (hV : MixedCumulantsVanish φ S)
    (hX : ∀ i a,X i a∈S i) (hSame : SameJointMoments φ X) (color : α→ι) (N : ℕ) :
    freeCum φ (fun a => normalizedSum X N (color a)) s =
      ((N+1:ℕ):ℂ)*cltScale N^s.card*freeCum φ (fun a => X 0 (color a)) s := by
  let e := s.orderEmbOfFin rfl
  have he : (univ : Finset (Fin s.card)).map e.toEmbedding=s := Finset.map_orderEmbOfFin_univ s rfl
  have ha := freeCum_map e φ (fun a => normalizedSum X N (color a)) univ
  have hb := freeCum_map e φ (fun a => X 0 (color a)) univ
  rw [he] at ha hb
  rw [ha,hb]
  exact normalizedSum_freeCum φ X S hV hX hSame s.card hs.card_pos (color ∘ e) N

theorem freeCum_two_word {α : Type*} [LinearOrder α] (s : Finset α) (hcard : s.card=2)
    (φ : A→ₗ[ℂ] ℂ) (x : α→A) (hz : ∀ a,φ (x a)=0) :
    freeCum φ x s=φ (wordProd s x) := by
  classical
  have hs : s.Nonempty := card_pos.mp (by omega)
  have hpart (P : NCPartition s) (hP : P≠⊤) : cumulantPart φ x P=0 := by
    obtain ⟨B,hB⟩ := P.val.parts_nonempty hs.ne_empty
    have hc := proper_part_card_lt P hP B hB
    have hc' := card_pos.mpr (P.val.nonempty_of_mem_parts hB)
    have hh : B.card=1 := by omega
    obtain ⟨a,rfl⟩ := card_eq_one.mp hh
    rw [cumulantPart_factor]
    apply Finset.prod_eq_zero hB
    rw [freeCum_singleton,hz]
  have hm := momentPart_sum φ x (⊤ : NCPartition s)
  rw [Iic_top,momentPart_top _ _ _ hs] at hm
  rw [Finset.sum_eq_single (⊤ : NCPartition s)] at hm
  · exact hm.symm
  · intro P _ hP
    exact hpart P hP
  · simp

theorem normalized_word_limit {α : Type*} [LinearOrder α] (s : Finset α) (hs : s.Nonempty)
    (φ : A→ₗ[ℂ] ℂ) (X : ℕ→ι→A) (S : ℕ→Subalgebra ℂ A) (hV : MixedCumulantsVanish φ S)
    (hX : ∀ i a,X i a∈S i) (hSame : SameJointMoments φ X) (hz : ∀ i a,φ (X i a)=0)
    (color : α→ι) :
    Tendsto (fun N => freeCum φ (fun a => normalizedSum X N (color a)) s) atTop
      (𝓝 (if s.card=2 then φ (wordProd s (fun a=>X 0 (color a))) else 0)) := by
  have hf N := normalized_word_formula s hs φ X S hV hX hSame color N
  simp_rw [hf]
  have hp := hs.card_pos
  by_cases h1 : s.card=1
  · have h0 : freeCum φ (fun a => X 0 (color a)) s=0 := by
      obtain ⟨a,ha⟩ := card_eq_one.mp h1
      rw [ha,freeCum_singleton,hz]
    simp [h0,show s.card≠2 by omega]
  by_cases h2 : s.card=2
  · have hb := freeCum_two_word s h2 φ (fun a=>X 0 (color a)) (fun a=>hz 0 (color a))
    simp only [h2,hb]
    have he (N : ℕ) : (((N+1:ℕ):ℂ))*cltScale N^2=1 := by
      simpa using cltScale_factor N 2 (by omega)
    simp_rw [he,one_mul]
    exact tendsto_const_nhds
  · rw [ite_eq_right h2]
    exact cltScale_high_order s.card (by omega) _


def pairWeight {α : Type*} [LinearOrder α] (c : ι→ι→ℂ) (color : α→ι) (B : Finset α) : ℂ :=
  match B.sort with
  | [a,b] => c (color a) (color b)
  | _ => 0

def semicircularMoment {α : Type*} [LinearOrder α] (c : ι→ι→ℂ) (s : Finset α) (color : α→ι) : ℂ :=
  ∑ P : NCPartition s, if ∀ B∈P.val.parts,B.card=2 then
    ∏ B∈P.val.parts, pairWeight c color B else 0

theorem pairWeight_eq_moment {α : Type*} [LinearOrder α] (B : Finset α) (hb : B.card=2)
    (φ : A→ₗ[ℂ] ℂ) (x : ι→A) (color : α→ι) :
    pairWeight (fun i j=>φ (x i*x j)) color B=φ (wordProd B (x∘color)) := by
  have hlen : B.sort.length=2 := by simpa using hb
  obtain ⟨a,b,h⟩ := List.length_eq_two.mp hlen
  simp [pairWeight,wordProd,h,Function.comp_def]

theorem momentPart_top_all {α : Type*} [LinearOrder α] (s : Finset α)
    (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (x : α→A) :
    momentPart φ x (⊤ : NCPartition s)=φ (wordProd s x) := by
  by_cases hs : s.Nonempty
  · exact momentPart_top φ x s hs
  · have he := not_nonempty_iff_eq_empty.mp hs
    subst s
    have hparts : (⊤ : Finpartition (∅ : Finset α)).parts=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      exact (⊤ : Finpartition (∅ : Finset α)).ne_empty hB
        (Finset.subset_empty.mp ((⊤ : Finpartition (∅ : Finset α)).subset hB))
    unfold momentPart wordProd
    change (∏ B∈(⊤ : Finpartition (∅ : Finset α)).parts,φ _) = _
    simp [hparts,hφ]

theorem free_central_limit_ordered {α : Type*} [LinearOrder α] (s : Finset α)
    (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (X : ℕ→ι→A) (S : ℕ→Subalgebra ℂ A)
    (hFree : FreelyIndependent φ S) (hX : ∀ i a,X i a∈S i)
    (hSame : SameJointMoments φ X) (hz : ∀ i a,φ (X i a)=0) (color : α→ι) :
    Tendsto (fun N => φ (wordProd s (fun a=>normalizedSum X N (color a)))) atTop
      (𝓝 (semicircularMoment (fun i j=>φ (X 0 i*X 0 j)) s color)) := by
  classical
  have hV := (freelyIndependent_iff_mixedCumulantsVanish φ hφ S).mp hFree
  have hm (N : ℕ) := momentPart_sum φ (fun a=>normalizedSum X N (color a)) (⊤ : NCPartition s)
  simp_rw [momentPart_top_all s φ hφ,Iic_top,cumulantPart_factor] at hm
  simp_rw [hm]
  unfold semicircularMoment
  apply tendsto_finsetSum
  intro P _
  have ht := tendsto_finsetProd (s:=P.val.parts) (fun B hB =>
    normalized_word_limit B (P.val.nonempty_of_mem_parts hB) φ X S hV hX hSame hz color)
  convert ht using 2
  by_cases hP : ∀ B∈P.val.parts,B.card=2
  · rw [ite_eq_left hP]
    apply Finset.prod_congr rfl
    intro B hB
    rw [ite_eq_left (hP B hB),pairWeight_eq_moment B (hP B hB) φ (X 0) color]
    rfl
  · push Not at hP
    obtain ⟨B,hB,hc⟩ := hP
    rw [ite_eq_right (fun h=>hc (h B hB))]
    symm
    apply Finset.prod_eq_zero hB
    rw [ite_eq_right hc]


end TruthMines.Core.Probability.FreeProbability
