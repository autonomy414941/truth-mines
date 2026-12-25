/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.SemicircularFamily
public import TruthMines.Core.Probability.FreeProbability.Pairings
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.SemicircleMoments

/-! # The one-dimensional free central limit theorem

Nica--Speicher, Lemma 8.9 and Theorem 8.10: all even moments are Catalan
numbers times the appropriate variance power, all odd moments vanish.
The result is a genuine real compactly supported semicircular measure. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Topology
namespace TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

variable {α ι A : Type*} [LinearOrder α] [Ring A] [Algebra ℂ A]

theorem semicircularMoment_const_odd (s : Finset α) (h : Odd s.card) (c : ℂ) (color : α→ι) :
    semicircularMoment (fun _ _=>c) s color=0 := by
  unfold semicircularMoment
  apply Finset.sum_eq_zero
  intro P _
  rw [ite_eq_right]
  intro hP
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := even_card_of_pairing (⟨P,hP⟩ : NCPairing s)
  omega

theorem semicircularMoment_const_even (s : Finset α) (m : ℕ) (h : s.card=2*m)
    (c : ℂ) (color : α→ι) :
    semicircularMoment (fun _ _=>c) s color=(catalan m:ℂ)*c^m := by
  classical
  unfold semicircularMoment
  rw [← Finset.sum_filter,Finset.sum_subtype (p:=fun P : NCPartition s=>∀ B∈P.val.parts,B.card=2) _ (by simp)]
  have he (P : NCPairing s) : (∏ B∈P.val.val.parts,pairWeight (fun _ _=>c) color B)=c^m := by
    have hh : (∑ B∈P.val.val.parts,B.card)=∑ _∈P.val.val.parts,(2:ℕ) :=
      Finset.sum_congr rfl (fun B hB=>P.property B hB)
    have hc := P.val.val.sum_card_parts
    rw [hh,Finset.sum_const,Nat.nsmul_eq_mul,h] at hc
    have hp : P.val.val.parts.card=m := by omega
    rw [show (∏ B∈P.val.val.parts,pairWeight (fun _ _=>c) color B)=∏ _∈P.val.val.parts,c from
      Finset.prod_congr rfl (fun B hB=>by
        have hlen : B.sort.length=2 := by simpa using P.property B hB
        obtain ⟨a,b,hab⟩ := List.length_eq_two.mp hlen
        simp [pairWeight,hab]),Finset.prod_const,hp]
  simp_rw [he]
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,pairing_card_even h]

private theorem wordProd_const (s : Finset α) (x : A) : wordProd s (fun _=>x)=x^s.card := by
  unfold wordProd
  change ((s.sort).map (Function.const α x)).prod=_
  rw [List.map_const,List.prod_replicate,Finset.length_sort]

/-- Voiculescu's scalar free CLT in moments, with a concrete real semicircular
law. The input variance and centering are the usual probabilistic ones. -/
theorem free_central_limit_scalar (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (x : ℕ→A) (S : ℕ→Subalgebra ℂ A) (hFree : FreelyIndependent φ S)
    (hx : ∀ i,x i∈S i) (hSame : ∀ i n,φ (x i^n)=φ (x 0^n)) (hz : ∀ i,φ (x i)=0)
    (σ : ℝ) (hVar : φ (x 0*x 0)=(σ:ℂ)^2) (n : ℕ) :
    Tendsto (fun N=>φ ((cltScale N • ∑ i : Fin (N+1),x i.val)^n)) atTop
      (𝓝 (((∫ t : ℝ,t^n ∂semicircleLaw σ):ℝ):ℂ)) := by
  let X : ℕ→Unit→A := fun i _=>x i
  have hSame' : SameJointMoments φ X := by
    intro i m color
    have he (j : ℕ) : (List.ofFn (fun a=>X j (color a))).prod=x j^m := by
      change (List.ofFn (fun _ : Fin m=>x j)).prod=_
      rw [List.ofFn_const,List.prod_replicate]
    rw [he,he]
    exact hSame i m
  have ht := free_central_limit_ordered (univ : Finset (Fin n)) φ hφ X S hFree
    (fun i _=>hx i) hSame' (fun i _=>hz i) (fun _=>())
  have hw (N : ℕ) :
      wordProd (univ : Finset (Fin n)) (fun a=>normalizedSum X N ((fun _ : Fin n=>()) a)) =
        (cltScale N • ∑ i : Fin (N+1),x i.val)^n := by
    rw [wordProd_const,card_univ,Fintype.card_fin]
    rfl
  simp_rw [hw] at ht
  have hcov : (fun i j : Unit=>φ (X 0 i*X 0 j))=(fun _ _=>(σ:ℂ)^2) := by
    funext i j
    exact hVar
  rw [hcov] at ht
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · have hn : n=2*m := by omega
    rw [semicircularMoment_const_even _ m (by simp [hn])] at ht
    rw [hn,semicircleLaw_even_moment]
    push_cast
    rw [pow_mul]
    rwa [hn] at ht
  · have hn : n=2*m+1 := hm
    rw [semicircularMoment_const_odd _ (by simpa using (show Odd n from ⟨m,hm⟩))] at ht
    rw [hn,semicircleLaw_odd_moment,Complex.ofReal_zero]
    rwa [hn] at ht

end TruthMines.Core.Probability.FreeProbability
