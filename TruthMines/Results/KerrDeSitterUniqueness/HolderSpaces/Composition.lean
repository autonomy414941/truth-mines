/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.Inclusion
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! # Composition of bounded Hölder jets

A localized Fréchet-jet estimate in terms of actual derivatives, including
two-point estimates for every derivative. The composition estimate follows
directly from Mathlib's ordered-partition form of Faà di Bruno's formula.
There is no smooth-density assumption about big Hölder spaces.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal Topology ContDiff BigOperators

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Supremum and two-point bounds on actual derivatives through order m,
on a subset of a normed space. Differentiability is at the ambient points. -/
structure HolderJetBoundsOn (m : ℕ) (α : ℝ≥0) (C : ℝ) (f : E → F) (s : Set E) : Prop where
  smooth : ∀ x ∈ s, ContDiffAt ℝ m f x
  norm_le : ∀ n : ℕ, n ≤ m → ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C
  norm_sub_le : ∀ n : ℕ, n ≤ m → ∀ x ∈ s, ∀ y ∈ s,
    ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤ C * dist x y ^ (α:ℝ)

namespace HolderJetBoundsOn

variable {m : ℕ} {α : ℝ≥0} {C : ℝ} {f : E → F} {s : Set E}

theorem mono (h : HolderJetBoundsOn m α C f s) {t : Set E} (hst : t ⊆ s) :
    HolderJetBoundsOn m α C f t :=
  ⟨fun x hx => h.smooth x (hst hx),
    fun n hn x hx => h.norm_le n hn x (hst hx),
    fun n hn x hx y hy => h.norm_sub_le n hn x (hst hx) y (hst hy)⟩

theorem ofBoundedHolder (u : BoundedHolder E F m α) (hα : α ≤ 1) :
    HolderJetBoundsOn m α (2*‖u‖) (u : E → F) univ := by
  refine ⟨fun x _ => u.contDiff.contDiffAt, ?_, ?_⟩
  · intro n hn x _
    exact (((u.norm_le_iff ‖u‖₊).1 le_rfl).1 n hn x).trans (by
      rw [coe_nnnorm]; linarith [norm_nonneg u])
  · intro n hn x _ y _
    have h := (BoundedHolder.iteratedFDeriv_holderWith_lower u hn hα).dist_le x y
    rw [dist_eq_norm] at h
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm] using h

theorem hasBoundedHolder (h : HolderJetBoundsOn m α C f univ) (hC : 0 ≤ C) :
    HasBoundedHolder m α f := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => h.smooth x (mem_univ _),
    C.toNNReal, ?_, ?_⟩
  · intro n hn x
    simpa only [Real.coe_toNNReal _ hC] using h.norm_le n hn x (mem_univ _)
  · apply (holderWith_iff_differenceQuotient_le _ α _).2
    intro z
    have hp : 0 < dist z.val.1 z.val.2 ^ (α:ℝ) :=
      Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
    unfold differenceQuotient
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), mul_comm, ← div_eq_mul_inv]
    apply (div_le_iff₀ hp).2
    simpa only [Real.coe_toNNReal _ hC] using
      h.norm_sub_le m le_rfl z.val.1 (mem_univ _) z.val.2 (mem_univ _)

private def partitionCount (m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (m+1), (Fintype.card (OrderedFinpartition n) : ℝ)

private theorem partitionCount_nonneg (m : ℕ) : 0 ≤ partitionCount m := by
  unfold partitionCount
  positivity

private theorem card_le_partitionCount {m n : ℕ} (hn : n ≤ m) :
    (Fintype.card (OrderedFinpartition n) : ℝ) ≤ partitionCount m :=
  Finset.single_le_sum (f := fun n => (Fintype.card (OrderedFinpartition n) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (by simpa)

private theorem derivative_comp_sum {f : E → F} {g : F → G} {x : E} {n : ℕ}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x)) (hn : n ≤ m) :
    iteratedFDeriv ℝ n (g ∘ f) x =
      ∑ c : OrderedFinpartition n,
        c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (f x))
          (fun i => iteratedFDeriv ℝ (c.partSize i) f x) := by
  rw [iteratedFDeriv_comp hg hf (by exact_mod_cast hn)]
  rfl

/-- Uniform composition of actual Hölder jets on arbitrary neighborhoods.
The map of the source is Lipschitz on the indicated subset; the constant
depends on its derivative estimates and the order, not on the outer function.
-/
theorem exists_comp_bound (m : ℕ) (α : ℝ≥0) (D : ℝ) (L : ℝ≥0) (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {f : E → F} {s : Set E} {t : Set F},
      HolderJetBoundsOn m α D f s → LipschitzOnWith L f s → MapsTo f s t →
      ∀ {C : ℝ} {g : F → G}, 0 ≤ C → HolderJetBoundsOn m α C g t →
      HolderJetBoundsOn m α (K*C) (g ∘ f) s := by
  let K : ℝ := partitionCount m * ((m:ℝ) + (L:ℝ)^(α:ℝ) + 1) * D^(m+1)
  have hD0 : 0 ≤ D := by linarith
  have hL : 0 ≤ (L:ℝ)^(α:ℝ) := Real.rpow_nonneg L.coe_nonneg _
  have hc0 : 0 ≤ partitionCount m := partitionCount_nonneg _
  have hK0 : 0 ≤ K := by
    exact mul_nonneg (mul_nonneg (partitionCount_nonneg _) (by positivity)) (by positivity)
  refine ⟨K, hK0, ?_⟩
  intro f s t hf hLip hMaps C g hC hg
  refine ⟨fun x hx => (hg.smooth (f x) (hMaps hx)).comp x (hf.smooth x hx), ?_, ?_⟩
  · intro n hn x hx
    rw [derivative_comp_sum (hf.smooth x hx) (hg.smooth _ (hMaps hx)) hn]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ c : OrderedFinpartition n, C * D^(m+1) := by
        apply Finset.sum_le_sum
        intro c _
        refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
        have hprod : ∏ i : Fin c.length,
            ‖iteratedFDeriv ℝ (c.partSize i) f x‖ ≤ D^c.length := by
          calc
            _ ≤ ∏ _ : Fin c.length, D := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun i _ => hf.norm_le _ ((c.partSize_le i).trans hn) x hx)
            _ = _ := by simp
        have hpow : D^c.length ≤ D^(m+1) :=
          pow_le_pow_right₀ hD (c.length_le.trans (hn.trans (Nat.le_succ _)))
        exact mul_le_mul (hg.norm_le _ (c.length_le.trans hn) _ (hMaps hx))
          (hprod.trans hpow) (by positivity) hC
      _ = (Fintype.card (OrderedFinpartition n) : ℝ) * (C * D^(m+1)) := by simp
      _ ≤ K*C := by
        have hc := card_le_partitionCount hn
        have hh : 1 ≤ (m:ℝ) + (L:ℝ)^(α:ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) m]
        dsimp [K]
        calc
          _ ≤ partitionCount m * (C * D^(m+1)) := by gcongr
          _ = partitionCount m * 1 * D^(m+1) * C := by ring
          _ ≤ _ := by gcongr
  · intro n hn x hx y hy
    rw [derivative_comp_sum (hf.smooth x hx) (hg.smooth _ (hMaps hx)) hn,
      derivative_comp_sum (hf.smooth y hy) (hg.smooth _ (hMaps hy)) hn, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    let r := dist x y ^ (α:ℝ)
    have hr : 0 ≤ r := Real.rpow_nonneg dist_nonneg _
    have hdist : dist (f x) (f y) ^ (α:ℝ) ≤ (L:ℝ)^(α:ℝ)*r := by
      rw [← Real.mul_rpow L.coe_nonneg dist_nonneg]
      exact Real.rpow_le_rpow dist_nonneg (hLip.dist_le_mul x hx y hy) α.coe_nonneg
    calc
      _ ≤ ∑ c : OrderedFinpartition n,
          ((m:ℝ)+(L:ℝ)^(α:ℝ)+1) * D^(m+1) * C * r := by
        apply Finset.sum_le_sum
        intro c _
        let p := fun i : Fin c.length => iteratedFDeriv ℝ (c.partSize i) f x
        let q := fun i : Fin c.length => iteratedFDeriv ℝ (c.partSize i) f y
        have hp : ‖p‖ ≤ D := (pi_norm_le_iff_of_nonneg hD0).2
          fun i => hf.norm_le _ ((c.partSize_le i).trans hn) x hx
        have hq : ‖q‖ ≤ D := (pi_norm_le_iff_of_nonneg hD0).2
          fun i => hf.norm_le _ ((c.partSize_le i).trans hn) y hy
        have hpq : ‖p-q‖ ≤ D*r := (pi_norm_le_iff_of_nonneg (mul_nonneg hD0 hr)).2
          fun i => hf.norm_sub_le _ ((c.partSize_le i).trans hn) x hx y hy
        have hmax : max ‖p‖ ‖q‖ ^ (c.length-1) ≤ D^m := by
          calc
            _ ≤ D^(c.length-1) := by gcongr; exact max_le hp hq
            _ ≤ D^m := pow_le_pow_right₀ hD ((Nat.sub_le _ _).trans (c.length_le.trans hn))
        have hprod : ∏ i : Fin c.length, ‖q i‖ ≤ D^m := by
          calc
            _ ≤ ∏ _ : Fin c.length, D := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                (fun i _ => hf.norm_le _ ((c.partSize_le i).trans hn) y hy)
            _ = D^c.length := by simp
            _ ≤ D^m := pow_le_pow_right₀ hD (c.length_le.trans hn)
        have hg₁ := hg.norm_le _ (c.length_le.trans hn) _ (hMaps hx)
        have hg₂ := (hg.norm_sub_le _ (c.length_le.trans hn) _ (hMaps hx) _ (hMaps hy)).trans
          (mul_le_mul_of_nonneg_left hdist hC)
        refine (c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le
          (iteratedFDeriv ℝ c.length g (f x)) (iteratedFDeriv ℝ c.length g (f y)) p q).trans ?_
        calc
          _ ≤ C * (m:ℝ) * D^m * (D*r) + (C*((L:ℝ)^(α:ℝ)*r))*D^m := by
            have hlen : (c.length:ℝ) ≤ m := by exact_mod_cast c.length_le.trans hn
            gcongr
          _ ≤ _ := by
            have hd : D^m ≤ D^(m+1) := pow_le_pow_right₀ hD (Nat.le_succ _)
            calc
              _ ≤ C * (m:ℝ) * D^m * (D*r) + (C*((L:ℝ)^(α:ℝ)*r))*D^(m+1) := by gcongr
              _ ≤ _ := by
                rw [pow_succ]
                nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hD0 m) hD0) (mul_nonneg hC hr)]
      _ = (Fintype.card (OrderedFinpartition n) : ℝ) *
          (((m:ℝ)+(L:ℝ)^(α:ℝ)+1) * D^(m+1) * C * r) := by simp
      _ ≤ K*C*r := by
        have hc := card_le_partitionCount hn
        dsimp [K]
        calc
          _ ≤ partitionCount m * (((m:ℝ)+(L:ℝ)^(α:ℝ)+1) * D^(m+1) * C * r) := by gcongr
          _ = _ := by ring

end HolderJetBoundsOn

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
