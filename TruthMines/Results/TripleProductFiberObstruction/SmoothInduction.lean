/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.DiagonalLevel

/-!
# Normalized smooth Whittaker functions

Use compact induction from the full upper unipotent subgroup, with
right invariance by the subgroup diagonal modulo the maximal ideal.
This supplies a geometric example, without using the Plancherel theorem
or imposing any identification with irreducible representations.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix Filter Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic

variable {n : ℕ} {D : InducingData} {ε : K}

public lemma induced (D : InducingData) (n : ℕ) (he : ‖ε‖ = 1) :
    ∃ W : Whittaker D ε n, (∀ p, W.val (p,1) = 1) ∧
      (∀ p g, W.val (p,g) ≠ 0 → ∃ u : Gn.N n K, u.val⁻¹ * g ∈ diagonalLevel n) ∧
      ∀ p k, k ∈ diagonalLevel n → W.val (p,k) = 1 := by
  classical
  let A := diagonalLevel n
  let supp (g : G n) (u : Gn.N n K) := u.val⁻¹ * g ∈ A
  let φ (u : Gn.N n K) := D.ψ (ε * globalSimpleRootSum u)
  have hadd (u v : Gn.N n K) : φ (u*v) = φ u * φ v := by
    rw [show φ (u*v) = D.ψ _ from rfl,globalSimpleRootSum_mul,mul_add,AddChar.map_add_eq_mul]
  let W (g : G n) := if h : ∃ u, supp g u then φ h.choose else 0
  have hs (g : G n) (u : Gn.N n K) (h : supp g u) : W g = φ u := by
    have hex : ∃ v, supp g v := ⟨u,h⟩
    let v := hex.choose
    have h' := A.mul_mem hex.choose_spec (A.inv_mem h)
    rw [_root_.mul_inv_rev,← mul_assoc, mul_assoc _ g, mul_inv_cancel, mul_one, inv_inv] at h'
    have ht := small_roots (v⁻¹ * u) h'
    have hz : φ (v⁻¹ * u) = 1 := D.level.1 _ (by rw [norm_mul,he,one_mul]; exact ht)
    change (if h : ∃ u, supp g u then φ h.choose else 0) = φ u
    rw [dite_eq_left hex]
    calc
      _ = φ v * φ (v⁻¹ * u) := by rw [hz,mul_one]
      _ = _ := by rw [← hadd,mul_inv_cancel_left]
  have hj (k : G n) (hk : k ∈ A) : W k = 1 := by
    simpa [φ] using hs k 1 (by simpa [supp] using hk)
  have hl : ∀ᶠ k in 𝓝 (1 : G n), ∀ g, W (g*k) = W g := by
    filter_upwards [level_nhds] with k hk
    intro g
    have hab (v : Gn.N n K) : supp (g*k) v ↔ supp g v := by
      unfold supp
      rw [← mul_assoc]
      exact A.mul_mem_cancel_right hk
    by_cases h : ∃ v, supp g v
    · obtain ⟨v,hv⟩ := h
      rw [hs _ _ ((hab v).mpr hv),hs _ _ hv]
    · have h' : ¬ ∃ v, supp (g*k) v := by simp_rw [hab]; exact h
      simp only [W,dite_eq_right h,dite_eq_right h']
  have hc : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro g
    apply (continuousAt_const (y := W g)).congr
    have hi := (continuous_const (y := g⁻¹) |>.mul continuous_id).tendsto g
    simp only [Pi.mul_apply,id_eq,inv_mul_cancel] at hi
    filter_upwards [hi.eventually hl] with x hx
    simpa using (hx g).symm
  refine ⟨⟨⟨fun t => W t.2,hc.comp continuous_snd⟩,?_,?_⟩,fun _ => hj 1 A.one_mem,?_,fun _ => hj⟩
  · intro p u g
    change W (u.val * g) = φ u * W g
    by_cases h : ∃ v, supp g v
    · obtain ⟨v,hv⟩ := h
      have hg : supp (u.val * g) (u*v) := by simpa [supp,mul_assoc] using hv
      rw [hs _ _ hg,hs _ _ hv,hadd]
    · have h' : ¬ ∃ v, supp (u.val * g) v := by
        rintro ⟨v,hv⟩
        exact h ⟨u⁻¹*v,by simpa [supp,mul_assoc] using hv⟩
      simp only [W,dite_eq_right h,dite_eq_right h',mul_zero]
  · exact hl.mono fun _ hk _ => hk
  · intro p g hg
    by_contra h
    exact hg (show W g = 0 from dite_eq_right h)

private lemma upper_N (w : K) :
    ∃ u : Gn.N 2 K, u.val = upper w ∧ globalSimpleRootSum u = w := by
  have h : (Pattern.full 2).Fits (upper w).val := by
    intro i j hij
    change ¬ i < j at hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hij (by decide))
  refine ⟨⟨_,h⟩,rfl,?_⟩
  rw [globalSimpleRootSum_succ,Fin.sum_univ_one]
  rfl

private lemma root_N (w : K) :
    ∃ u : Gn.N 4 K, u.val = root w ∧ globalSimpleRootSum u = w := by
  have h : (Pattern.full 4).Fits (root w).val := by
    intro i j hij
    change ¬ i < j at hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hij (by decide))
  refine ⟨⟨_,h⟩,rfl,?_⟩
  rw [globalSimpleRootSum_succ,Fin.sum_univ_three]
  change (0 : K) + 0 + w = w
  rw [zero_add,zero_add]

public lemma probes_exist (D : InducingData) : Nonempty (Probes D) := by
  obtain ⟨A,ha,_⟩ := induced D 4 (ε := 1) norm_one
  obtain ⟨B,hb,_⟩ := induced D 2 (ε := -1) (by simp)
  refine ⟨⟨fun p g => A.val (p,g),fun p y => B.val (p,y),?_,?_,?_,hb,B.smooth⟩⟩
  · intro p w g
    obtain ⟨u,hu,hs⟩ := root_N w
    simpa only [hu,hs,one_mul] using A.equivariant p u g
  · intro p w y
    obtain ⟨u,hu,hs⟩ := upper_N w
    simpa only [hu,hs,neg_one_mul] using B.equivariant p u y
  · filter_upwards [A.smooth] with g hg
    exact fun p => by simpa only [one_mul,ha] using hg p 1

end TruthMines.Results.TripleProductFiberObstruction.Chart
