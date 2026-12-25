/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.RootBlock
public import TruthMines.Core.Probability.FreeProbability.STransformResolvent

/-! # Scalar moment–cumulant functional equation

The root block divides a noncrossing partition into the independent
gaps of a composition. This gives the exact simultaneous scalar
moment/cumulant identity in native formal power series.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability.RootBlock
open STransform

private def positiveAntidiag (n k : ℕ) : Finset (Fin k→₀ℕ) :=
  (finsuppAntidiag (univ : Finset (Fin k)) n).filter (fun l=>∀ i,0<l i)

private def compositionOfCoefficients (n k : ℕ) (l : Fin k→₀ℕ)
    (hl : l∈positiveAntidiag n k) : Composition n where
  blocks := List.ofFn (fun i=>l i)
  blocks_pos := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact (mem_filter.mp hl).2 i
  blocks_sum := by
    rw [List.sum_ofFn]
    exact (mem_finsuppAntidiag.mp (mem_filter.mp hl).1).1

private theorem compositionOfCoefficients_length (n k : ℕ) (l : Fin k→₀ℕ)
    (hl : l∈positiveAntidiag n k) :
    (compositionOfCoefficients n k l hl).length=k := List.length_ofFn

private theorem compositionOfCoefficients_weight (n k : ℕ) (l : Fin k→₀ℕ)
    (hl : l∈positiveAntidiag n k) (w : ℕ→ℂ) :
    (∏ i : Fin (compositionOfCoefficients n k l hl).length,
      w ((compositionOfCoefficients n k l hl).blocksFun i))=∏ i : Fin k,w (l i) := by
  apply Fintype.prod_equiv (Fin.castOrderIso (compositionOfCoefficients_length n k l hl)).toEquiv
  intro i
  let j : Fin (List.ofFn (fun i : Fin k=>l i)).length := ⟨i,by
    rw [List.length_ofFn]
    simpa only [compositionOfCoefficients_length] using i.isLt⟩
  change w ((List.ofFn (fun i : Fin k=>l i)).get j)=_
  rw [List.get_ofFn]
  rfl

/-- Positive compositions index the coefficient of a power of a series
with zero constant term, using the native convolution antidiagonal. -/
theorem coeff_pow_compositions (p : ℂ⟦X⟧) (hp : p.constantCoeff=0) (n k : ℕ) :
    PowerSeries.coeff n (p^k)=
      ∑ c∈(univ : Finset (Composition n)).filter (fun c=>c.length=k),
        ∏ i : Fin c.length,PowerSeries.coeff (c.blocksFun i) p := by
  classical
  have hpow : (∏ _ : Fin k,p)=p^k := by simp
  rw [← hpow,PowerSeries.coeff_prod]
  calc
    _ = ∑ l∈positiveAntidiag n k,∏ i : Fin k,PowerSeries.coeff (l i) p := by
      symm
      apply sum_subset (filter_subset _ _)
      intro l hl hnot
      have h : ¬∀ i : Fin k,0<l i := fun h=>hnot (mem_filter.mpr ⟨hl,h⟩)
      push Not at h
      obtain ⟨i,hi⟩ := h
      have hzero : l i=0 := Nat.eq_zero_of_le_zero hi
      exact prod_eq_zero (mem_univ i) (by rwa [hzero,PowerSeries.coeff_zero_eq_constantCoeff_apply])
    _ = _ := by
      apply sum_bij (fun l hl=>compositionOfCoefficients n k l hl)
      · intro l hl
        exact mem_filter.mpr ⟨mem_univ _,compositionOfCoefficients_length _ _ _ _⟩
      · intro l hl m hm he
        have h := congrArg Composition.blocks he
        change List.ofFn (fun i=>l i)=List.ofFn (fun i=>m i) at h
        exact Finsupp.ext (congrFun (List.ofFn_injective h))
      · intro c hc
        have he := (mem_filter.mp hc).2
        subst k
        let l : Fin c.length→₀ℕ := Finsupp.equivFunOnFinite.symm c.blocksFun
        have hval (i : Fin c.length) : l i=c.blocksFun i := by simp [l]
        have hl : l∈positiveAntidiag n c.length := by
          apply mem_filter.mpr
          refine ⟨mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩,?_⟩
          · simp_rw [hval,c.sum_blocksFun]
          · intro i
            rw [hval]
            exact c.one_le_blocksFun i
        refine ⟨l,hl,?_⟩
        apply Composition.ext
        change List.ofFn (fun i=>l i)=c.blocks
        simp_rw [hval]
        exact c.ofFn_blocksFun
      · intro l hl
        exact (compositionOfCoefficients_weight n k l hl (fun j=>PowerSeries.coeff j p)).symm

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The positive-order scalar free cumulants, using the existing
Möbius inversion on actual noncrossing partitions. -/
def scalarCumulant (φ : A→ₗ[ℂ] ℂ) (a : A) (n : ℕ) : ℂ :=
  freeCum φ (fun _ : Fin n=>a) univ

theorem freeCum_const_card {α : Type*} [LinearOrder α] (s : Finset α)
    (φ : A→ₗ[ℂ] ℂ) (a : A) :
    freeCum φ (fun _ : α=>a) s=scalarCumulant φ a s.card := by
  have h := freeCum_map (s.orderEmbOfFin rfl) φ (fun _ : α=>a) univ
  rw [Finset.map_orderEmbOfFin_univ] at h
  exact h

omit [Algebra ℂ A] in
private theorem wordProd_constant {α : Type*} [LinearOrder α] (s : Finset α) (a : A) :
    wordProd s (fun _=>a)=a^s.card := by
  unfold wordProd
  change ((s.sort).map (Function.const α a)).prod=_
  rw [List.map_const,List.prod_replicate,Finset.length_sort]

theorem moments_as_cumulants {α : Type*} [LinearOrder α] (s : Finset α)
    (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (∑ P : NCPartition s,∏ B∈P.val.parts,freeCum φ (fun _=>a) B)=φ (a^s.card) := by
  have h := momentPart_sum φ (fun _ : α=>a) (⊤ : NCPartition s)
  simp only [Iic_top,cumulantPart_factor] at h
  rw [← h]
  by_cases hs : s.Nonempty
  · rw [momentPart_top _ _ _ hs,wordProd_constant]
  · have he : s=∅ := not_nonempty_iff_eq_empty.mp hs
    subst s
    have hEmpty : (⊤ : Finpartition (∅ : Finset α)).parts=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro B hB
      exact (⊤ : Finpartition (∅ : Finset α)).ne_empty hB
        (Finset.subset_empty.mp ((⊤ : Finpartition (∅ : Finset α)).subset hB))
    rw [show momentPart φ (fun _ : α=>a) (⊤ : NCPartition (∅ : Finset α))=1 by
      change (∏ B∈(⊤ : Finpartition (∅ : Finset α)).parts,φ (wordProd B (fun _=>a)))=1
      rw [hEmpty,prod_empty]]
    simp [hφ]

/-- The scalar moment/root-block equation in degree n. -/
theorem moment_root_compositions (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) {n : ℕ} (hn : 0<n) :
    φ (a^n)=∑ c : Composition n,scalarCumulant φ a c.length*
      ∏ i : Fin c.length,φ (a^(c.blocksFun i-1)) := by
  have hsum := moments_as_cumulants (univ : Finset (Fin n)) φ hφ a
  simp only [card_univ,Fintype.card_fin] at hsum
  rw [← hsum,sum_root_weights hn]
  apply sum_congr rfl
  intro c _
  rw [freeCum_const_card,rootSet_card]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [moments_as_cumulants _ φ hφ a,gapSet_card]

/-- Cumulant generating series in the convention with zero constant
coefficient and the nth cumulant at degree n. -/
def cumulantSeries (φ : A→ₗ[ℂ] ℂ) (a : A) : ℂ⟦X⟧ :=
  PowerSeries.mk (fun n=>if n=0 then 0 else scalarCumulant φ a n)

@[simp] theorem cumulantSeries_coeff (φ : A→ₗ[ℂ] ℂ) (a : A) (n : ℕ) :
    PowerSeries.coeff n (cumulantSeries φ a)=if n=0 then 0 else scalarCumulant φ a n :=
  PowerSeries.coeff_mk _ _

/-- Nica–Speicher's scalar moment–cumulant functional equation. -/
theorem cumulantSeries_moment_equation (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) :
    (cumulantSeries φ a).subst (X*powerMoments φ a)=momentSeries φ a := by
  classical
  let F : ℂ⟦X⟧ := X*powerMoments φ a
  have hF : F.constantCoeff=0 := by simp [F]
  ext n
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hF)]
  have hsupport : Function.support (fun d : ℕ=> PowerSeries.coeff d (cumulantSeries φ a) •
        PowerSeries.coeff n (F^d)) ⊆ (range (n+1) : Set ℕ) := by
    intro d hd
    by_contra h
    have hd' : n<d := by simpa using h
    have hz : PowerSeries.coeff n (F^d)=0 :=
      PowerSeries.coeff_of_lt_order _ ((by exact_mod_cast hd' : (n:ℕ∞)<d).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hF))
    exact hd (by simp [hz])
  rw [finsum_eq_sum_of_support_subset _ hsupport]
  by_cases hn : n=0
  · subst n
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,momentSeries_const φ hφ,cumulantSeries]
  · have hn' : 0<n := Nat.pos_of_ne_zero hn
    have hM : PowerSeries.coeff n (momentSeries φ a)=φ (a^n) := by
      simp [momentSeries,PowerSeries.coeff_one,hn]
    rw [hM,moment_root_compositions φ hφ a hn']
    simp_rw [coeff_pow_compositions F hF,smul_eq_mul,sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    have hlen : c.length≠0 := (c.length_pos_iff.mpr hn').ne'
    have hi : c.length∈range (n+1) := mem_range.mpr (Nat.lt_succ_of_le c.length_le)
    rw [sum_eq_single_of_mem c.length hi]
    · rw [cumulantSeries_coeff,ite_eq_right hlen,ite_eq_left rfl]
      congr 1
      apply prod_congr rfl
      intro i _
      have hpos : 0<c.blocksFun i := c.one_le_blocksFun i
      have hk : c.blocksFun i=(c.blocksFun i-1)+1 := by omega
      rw [hk]
      exact (PowerSeries.coeff_succ_X_mul _ _).trans (powerMoments_coeff _ _ _)
    · intro k hk hne
      rw [ite_eq_right (Ne.symm hne),mul_zero]

end TruthMines.Core.Probability.FreeProbability.RootBlock
