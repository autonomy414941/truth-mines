module

public import TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory.Compact
public import TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory.Stability

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Data.Nat.Pairing

/-!
# Polar decomposition, Kasparov's stabilization theorem, and `K₀(𝒦_B(ℋ_B)) ≃+ K₀(B)`

This file proves:

* **Countably generated Hilbert C*-modules** `CountablyGenerated B E` and basic closure
  properties (direct sums, unitary equivalences).
* **Polar decomposition unitary** `unitaryOfDenseRange`: any adjointable operator
  `T : Adjointable B F₁ F₂` with dense range and dense-range adjoint yields a unitary equivalence
  `AdjointableEquiv B F₁ F₂` via the strong limit of `T (T* T + 1/(k+1))^{-1/2}`.
* **Kasparov's Stabilization Theorem** (Kasparov 1980 Thm. 2 / Lance Thm. 6.2):
  for any (possibly non-unital) C*-algebra `B` and any countably generated complete right Hilbert
  `B`-module `E`,
  `kasparov_stabilization : AdjointableEquiv B (DirectSumMod B E (StdHilbert B)) (StdHilbert B)`.
* **Stability of `K₀` under compact operators on `ℋ_B`**:
  `K0.compactEquiv B : K0 (CompactOps B (StdHilbert B)) ≃+ K0 B`, whose inverse is induced by
  the rank-one corner embedding `stdCornerCompact B : B →⋆ₙₐ[ℂ] CompactOps B (StdHilbert B)`.

## References

* G. G. Kasparov, *Hilbert C*-modules: theorems of Stinespring and Voiculescu*, J. Operator Theory
  4 (1980), 133–150, Theorem 2.
* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, Cambridge University
  Press, 1995, Ch. 6 (Theorem 6.2).
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press, 1998,
  §13.6.
-/

@[expose] public section

open scoped ComplexOrder NNReal BigOperators Matrix

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory

open TruthMines.Core.OperatorTheory.OperatorAlgebras.CStarKTheory

/-! ### Countably generated Hilbert C*-modules -/

section CountablyGen

variable (B E : Type*) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

/-- A right Hilbert `B`-module `E` is countably generated if there is a sequence `g : ℕ → E`
whose right `B`-linear span `span_ℂ { g n ⬝ b | n : ℕ, b : B }` is dense in `E`. -/
def CountablyGenerated : Prop :=
  ∃ g : ℕ → E, Dense (Submodule.span ℂ { y : E | ∃ (n : ℕ) (b : B), y = rsmul (g n) b } : Set E)

lemma countablyGenerated_of_equiv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    (hE : CountablyGenerated B E) (U : AdjointableEquiv B E F) :
    CountablyGenerated B F := by
  obtain ⟨g, hg⟩ := hE
  refine ⟨fun n => U (g n), ?_⟩
  let S_E := Submodule.span ℂ { y : E | ∃ (n : ℕ) (b : B), y = rsmul (g n) b }
  let S_F := Submodule.span ℂ { z : F | ∃ (n : ℕ) (b : B), z = rsmul (U (g n)) b }
  have hmap : ∀ x ∈ S_E, U x ∈ S_F := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨n, b, rfl⟩
      rw [U.toAdjointable.map_rsmul]
      exact Submodule.subset_span ⟨n, b, rfl⟩
    · simp [U.toAdjointable.map_zero]
    · intro a b _ _ ha hb; rw [U.toAdjointable.map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [U.toAdjointable.map_smul]; exact Submodule.smul_mem _ c ha
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hxE, hdist⟩ := Metric.mem_closure_iff.mp (hg (U.symm z)) ε hε
  refine ⟨U x, hmap x hxE, ?_⟩
  rw [dist_eq_norm, show z - U x = U (U.symm z - x) by rw [U.toAdjointable.map_sub, U.right_inv],
    U.norm_map]
  simpa [dist_eq_norm] using hdist

lemma countablyGenerated_directSum {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F]
    (hE : CountablyGenerated B E) (hF : CountablyGenerated B F) :
    CountablyGenerated B (DirectSumMod B E F) := by
  obtain ⟨g₁, hg₁⟩ := hE
  obtain ⟨g₂, hg₂⟩ := hF
  let g : ℕ → DirectSumMod B E F := fun n =>
    if n % 2 = 0 then inlOp B E F (g₁ (n / 2)) else inrOp B E F (g₂ (n / 2))
  refine ⟨g, ?_⟩
  let S := Submodule.span ℂ { z : DirectSumMod B E F | ∃ (n : ℕ) (b : B), z = rsmul (g n) b }
  have h1 : ∀ x ∈ Submodule.span ℂ { y : E | ∃ (n : ℕ) (b : B), y = rsmul (g₁ n) b },
      inlOp B E F x ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨n, b, rfl⟩
      rw [(inlOp B E F).map_rsmul]
      refine Submodule.subset_span ⟨2 * n, b, ?_⟩
      simp [g, Nat.mul_mod_right]
    · simp [(inlOp B E F).map_zero]
    · intro a b _ _ ha hb; rw [(inlOp B E F).map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [(inlOp B E F).map_smul]; exact Submodule.smul_mem _ c ha
  have h2 : ∀ y ∈ Submodule.span ℂ { z : F | ∃ (n : ℕ) (b : B), z = rsmul (g₂ n) b },
      inrOp B E F y ∈ S := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨n, b, rfl⟩
      rw [(inrOp B E F).map_rsmul]
      refine Submodule.subset_span ⟨2 * n + 1, b, ?_⟩
      have hd : (2 * n + 1) / 2 = n := by omega
      simp [g, hd]
    · simp [(inrOp B E F).map_zero]
    · intro a b _ _ ha hb; rw [(inrOp B E F).map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [(inrOp B E F).map_smul]; exact Submodule.smul_mem _ c ha
  intro p
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, hdx⟩ := Metric.mem_closure_iff.mp (hg₁ p.fst) (ε / 2) (half_pos hε)
  obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.mp (hg₂ p.snd) (ε / 2) (half_pos hε)
  refine ⟨inlOp B E F x + inrOp B E F y, Submodule.add_mem _ (h1 x hx) (h2 y hy), ?_⟩
  rw [dist_eq_norm]
  have hsplit : p - (inlOp B E F x + inrOp B E F y) =
      inlOp B E F (p.fst - x) + inrOp B E F (p.snd - y) := by
    apply (WithCStarModule.equiv Bᵐᵒᵖ (E × F)).injective
    ext <;> simp [inlOp, inrOp]
  rw [hsplit]
  have hinl : ∀ u : E, ‖inlOp B E F u‖ = ‖u‖ := fun u => by
    conv_lhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
    conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
    simp [inlOp, innerR, WithCStarModule.prod_inner]
  have hinr : ∀ v : F, ‖inrOp B E F v‖ = ‖v‖ := fun v => by
    conv_lhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
    conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
    simp [inrOp, innerR, WithCStarModule.prod_inner]
  calc ‖inlOp B E F (p.fst - x) + inrOp B E F (p.snd - y)‖
      ≤ ‖inlOp B E F (p.fst - x)‖ + ‖inrOp B E F (p.snd - y)‖ := norm_add_le _ _
    _ = ‖p.fst - x‖ + ‖p.snd - y‖ := by rw [hinl, hinr]
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hdx)
        (by simpa [dist_eq_norm] using hdy)
    _ = ε := add_halves ε

end CountablyGen

section CountablyGenUnital

variable (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- `StdFinite n B` is countably generated for any unital C*-algebra `B`. -/
lemma countablyGenerated_stdFinite_of_unital (n : ℕ) :
    CountablyGenerated B (StdFinite n B) := by
  let g : ℕ → StdFinite n B := fun k =>
    if h : k < n then stdFinBasis B n ⟨k, h⟩ 1 else 0
  refine ⟨g, fun v => ?_⟩
  have hmem : v ∈ Submodule.span ℂ { y : StdFinite n B | ∃ (k : ℕ) (b : B), y = rsmul (g k) b } := by
    have hv : v = ∑ i : Fin n, rsmul (stdFinBasis B n i 1) (v i).unop := by
      apply (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ)).injective
      ext i
      have hsum_apply : ∀ s : Finset (Fin n),
          (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ))
            (∑ j ∈ s, rsmul (stdFinBasis B n j 1) (v j).unop) i =
            ∑ j ∈ s, (WithCStarModule.equiv Bᵐᵒᵖ (Fin n → Bᵐᵒᵖ))
              (rsmul (stdFinBasis B n j 1) (v j).unop) i := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hsum_apply, Finset.sum_eq_single i]
      · simp [rsmul, stdFinBasis_apply, MulOpposite.op_unop]
      · intro j _ hj; simp [rsmul, stdFinBasis_apply, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hv]
    refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i.val, (v i).unop, ?_⟩
    simp [g, i.isLt]
  exact subset_closure hmem

/-- `StdHilbert B` is countably generated for any unital C*-algebra `B`. -/
lemma countablyGenerated_stdHilbert_of_unital :
    CountablyGenerated B (StdHilbert B) := by
  refine ⟨fun n => StdHilbert.stdSingle B n 1, fun x => ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (StdHilbert.tendsto_stdProj_apply x) ε hε
  let y := StdHilbert.stdProj B N x
  have hy_mem : y ∈ Submodule.span ℂ
      { z : StdHilbert B | ∃ (n : ℕ) (b : B), z = rsmul (StdHilbert.stdSingle B n 1) b } := by
    have heq : y = ∑ k ∈ Finset.range N, rsmul (StdHilbert.stdSingle B k 1) (x.seq k) := by
      apply StdHilbert.ext; intro m
      change (if m < N then x.seq m else 0) = _
      have hseq : ∀ s : Finset ℕ,
          (∑ k ∈ s, rsmul (StdHilbert.stdSingle B k 1) (x.seq k)).seq m =
            ∑ k ∈ s, (rsmul (StdHilbert.stdSingle B k 1) (x.seq k)).seq m := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hseq]
      by_cases hm : m < N
      · rw [ite_eq_left hm, Finset.sum_eq_single m]
        · simp [StdHilbert.stdSingle_apply_seq]
        · intro k _ hk; simp [StdHilbert.stdSingle_apply_seq, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_range.mpr hm) h
      · rw [ite_eq_right hm]
        refine (Finset.sum_eq_zero fun k hk => ?_).symm
        have hkm : m ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [StdHilbert.stdSingle_apply_seq, hkm]
    rw [heq]
    exact Submodule.sum_mem _ fun k _ => Submodule.subset_span ⟨k, x.seq k, rfl⟩
  refine ⟨y, hy_mem, ?_⟩
  simpa [dist_comm, y] using hN N le_rfl

end CountablyGenUnital

/-! ### Polar decomposition unitary for dense-range adjointable operators -/

section Polar

variable {B F₁ F₂ : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [SMul Bᵐᵒᵖ F₁] [CStarModule Bᵐᵒᵖ F₁]
  [CompleteSpace F₁]
variable [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [SMul Bᵐᵒᵖ F₂] [CStarModule Bᵐᵒᵖ F₂]
  [CompleteSpace F₂]

/-- Elementary uniform approximation bound: for `t ≥ 0` and `δ > 0`,
`|√t - t / √(t + δ)| ≤ √δ`. -/
private lemma abs_sqrt_sub_div_sqrt_le {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    |√t - t / √(t + δ)| ≤ √δ := by
  have htd : 0 < t + δ := by linarith
  have hs_pos : 0 < √(t + δ) := Real.sqrt_pos.mpr htd
  have hge : t / √(t + δ) ≤ √t := by
    rw [div_le_iff₀ hs_pos]
    calc t = √t * √t := (Real.mul_self_sqrt ht).symm
      _ ≤ √t * √(t + δ) := by gcongr; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have hdiff : √t - t / √(t + δ) = √t * (√(t + δ) - √t) / √(t + δ) := by
    field_simp [hs_pos.ne']
    nlinarith [Real.mul_self_sqrt ht]
  rw [hdiff, div_le_iff₀ hs_pos]
  have hrat : √(t + δ) - √t ≤ √δ := by
    have : √(t + δ) ≤ √t + √δ := by
      have hsq : (√(t + δ)) ^ 2 ≤ (√t + √δ) ^ 2 := by
        rw [Real.sq_sqrt htd.le]
        nlinarith [Real.sq_sqrt ht, Real.sq_sqrt hδ.le,
          mul_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg δ)]
      nlinarith [Real.sqrt_nonneg (t + δ), Real.sqrt_nonneg t, Real.sqrt_nonneg δ]
    linarith
  calc √t * (√(t + δ) - √t) ≤ √t * √δ := by gcongr
    _ ≤ √(t + δ) * √δ := by gcongr; linarith
    _ = √δ * √(t + δ) := mul_comm _ _

lemma adj_comp_self_nonneg (T : Adjointable B F₁ F₂) : 0 ≤ T.adj.comp T := by
  let j : Adjointable B F₁ F₁ →⋆ₙₐ[ℂ]
      Adjointable B (DirectSumMod B F₁ F₂) (DirectSumMod B F₁ F₂) :=
    { toFun := fun A => diagOp A 0
      map_smul' := fun c A => Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; ext <;> simp [diagOp, blockOp]
      map_zero' := Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; ext <;> simp [diagOp, blockOp]
      map_add' := fun A₁ A₂ => Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; ext <;> simp [diagOp, blockOp]
      map_mul' := fun A₁ A₂ => Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; ext <;> simp [diagOp, blockOp, Adjointable.mul_apply]
      map_star' := fun A => Adjointable.ext fun p => by
        apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective; ext <;> simp [diagOp, blockOp, Adjointable.star_apply, Adjointable.adj_apply] }
  have hj_inj : Function.Injective j := fun A₁ A₂ h => Adjointable.ext fun x => by
    have hx := congrArg (fun S : Adjointable B (DirectSumMod B F₁ F₂) _ =>
      ((WithCStarModule.equiv Bᵐᵒᵖ (F₁ × F₂)) (S (inlOp B F₁ F₂ x))).1) h
    simpa [j, diagOp, blockOp, inlOp] using hx
  let R : Adjointable B (DirectSumMod B F₁ F₂) (DirectSumMod B F₁ F₂) := blockOp 0 0 T 0
  have hj_eq : j (T.adj.comp T) = star R * R := Adjointable.ext fun p => by
    apply (WithCStarModule.equiv Bᵐᵒᵖ _).injective
    refine Prod.ext (by simp [j, R, diagOp, blockOp, Adjointable.mul_apply, Adjointable.star_apply, Adjointable.adj_apply, Adjointable.comp_apply])
      (by simp [j, R, diagOp, blockOp, Adjointable.mul_apply, Adjointable.star_apply, Adjointable.adj_apply, Adjointable.comp_apply])
  have hpos : 0 ≤ j (T.adj.comp T) := by rw [hj_eq]; exact star_mul_self_nonneg R
  rw [← map_zero j] at hpos
  exact (NonUnitalStarAlgHom.map_le_map_iff j hj_inj).mp hpos

lemma polar_right_inv_tendsto (T : Adjointable B F₁ F₂)
    (k : ℕ) (hδk : 0 < ((k + 1 : ℕ) : ℝ)⁻¹) :
    ‖(T.comp (cfc (fun t : ℝ => (√(t + ((k + 1 : ℕ) : ℝ)⁻¹))⁻¹) (T.adj.comp T))).comp
      (((cfc (fun t : ℝ => (√(t + ((k + 1 : ℕ) : ℝ)⁻¹))⁻¹) (T.adj.comp T)).comp T.adj).comp T) - T‖ ≤
      √(((k + 1 : ℕ) : ℝ)⁻¹) := by
  let a := T.adj.comp T
  have ha_nn : 0 ≤ a := adj_comp_self_nonneg T
  let δ : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  let g : ℝ → ℝ := fun t => (√(t + δ))⁻¹
  have hg_cont : ContinuousOn g (spectrum ℝ a) := fun t ht => by
    have hpos : 0 < √(t + δ) := Real.sqrt_pos.mpr (by linarith [spectrum_nonneg_of_nonneg ha_nn ht, hδk])
    exact ((continuousAt_id.add continuousAt_const).sqrt.inv₀ hpos.ne').continuousWithinAt
  have h1 : (T.comp (cfc g a)).comp (((cfc g a).comp T.adj).comp T) - T =
      T.comp (cfc (fun t : ℝ => t / (t + δ) - 1) a) := by
    apply Adjointable.ext; intro w
    change T (cfc g a (cfc g a (a w))) - T w = T (cfc (fun t => t / (t + δ) - 1) a w)
    rw [← T.map_sub]; congr 1
    have hid : cfc (fun t : ℝ => t) a = a := cfc_id ℝ a
    have hsub : cfc g a * cfc g a * a - 1 = cfc (fun t : ℝ => t / (t + δ) - 1) a := by
      conv_lhs => arg 1; arg 2; rw [← hid]
      rw [← cfc_mul g g a hg_cont hg_cont,
          ← cfc_mul (fun t => g t * g t) (fun t => t) a (hg_cont.mul hg_cont) continuousOn_id,
          ← cfc_one ℝ a,
          ← cfc_sub (fun t => g t * g t * t) (1 : ℝ → ℝ) a
            ((hg_cont.mul hg_cont).mul continuousOn_id) continuousOn_const]
      refine cfc_congr fun t ht => ?_
      have htd : 0 < t + δ := by linarith [spectrum_nonneg_of_nonneg ha_nn ht, hδk]
      dsimp only [g]; simp only [Pi.one_apply]
      field_simp [(Real.sqrt_pos.mpr htd).ne']; rw [Real.sq_sqrt htd.le]
    exact congrArg (fun S : Adjointable B F₁ F₁ => S w) hsub
  have hsq : ‖(T.comp (cfc g a)).comp (((cfc g a).comp T.adj).comp T) - T‖ ^ 2 ≤ δ := by
    rw [h1]
    have hnorm_sq : ‖T.comp (cfc (fun t : ℝ => t / (t + δ) - 1) a)‖ ^ 2 =
        ‖(T.comp (cfc (fun t : ℝ => t / (t + δ) - 1) a)).adj.comp
          (T.comp (cfc (fun t : ℝ => t / (t + δ) - 1) a))‖ := by
      rw [Adjointable.norm_adj_comp_self, sq]
    rw [hnorm_sq]
    let f : ℝ → ℝ := fun t => t / (t + δ) - 1
    have hf_cont : ContinuousOn f (spectrum ℝ a) := fun t ht =>
      ((continuousAt_id.div (continuousAt_id.add continuousAt_const)
        (show t + δ ≠ 0 by linarith [spectrum_nonneg_of_nonneg ha_nn ht, hδk])).sub
        continuousAt_const).continuousWithinAt
    have hfsa : star (cfc f a) = cfc f a := by
      rw [← cfc_star]; exact cfc_congr fun t _ => star_trivial _
    have hprod : (T.comp (cfc f a)).adj.comp (T.comp (cfc f a)) =
        cfc (fun t : ℝ => t * f t ^ 2) a := by
      change (cfc f a).adj.comp (T.adj.comp (T.comp (cfc f a))) = _
      rw [show (cfc f a).adj = cfc f a from hfsa]
      change cfc f a * a * cfc f a = _
      have hid : cfc (fun t : ℝ => t) a = a := cfc_id ℝ a
      conv_lhs => arg 1; arg 2; rw [← hid]
      rw [← cfc_mul f (fun t => t) a hf_cont continuousOn_id,
          ← cfc_mul (fun t => f t * t) f a (hf_cont.mul continuousOn_id) hf_cont]
      exact cfc_congr fun t _ => by ring
    rw [hprod]
    refine norm_cfc_le hδk.le fun t ht => ?_
    have htnn : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nn ht
    have htd : 0 < t + δ := by linarith [hδk]
    have heq : t * f t ^ 2 = t * δ ^ 2 / (t + δ) ^ 2 := by dsimp only [f]; field_simp; ring
    rw [heq, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    exact sub_nonneg.mp (by rw [show δ * (t + δ) ^ 2 - t * δ ^ 2 = δ * (t ^ 2 + t * δ + δ ^ 2) by ring]; positivity)
  calc _ = √(‖(T.comp (cfc g a)).comp (((cfc g a).comp T.adj).comp T) - T‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √δ := Real.sqrt_le_sqrt hsq

lemma polar_left_inv_bound (T : Adjointable B F₁ F₂)
    (k : ℕ) (hδk : 0 < ((k + 1 : ℕ) : ℝ)⁻¹) :
    ‖((cfc (fun t : ℝ => (√(t + ((k + 1 : ℕ) : ℝ)⁻¹))⁻¹) (T.adj.comp T)).comp T.adj).comp
      (T.comp (cfc (fun t : ℝ => (√(t + ((k + 1 : ℕ) : ℝ)⁻¹))⁻¹) (T.adj.comp T))) * (T.adj.comp T) -
      (T.adj.comp T)‖ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
  let a := T.adj.comp T
  have ha_nn : 0 ≤ a := adj_comp_self_nonneg T
  let δ : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  let g : ℝ → ℝ := fun t => (√(t + δ))⁻¹
  have hg_cont : ContinuousOn g (spectrum ℝ a) := fun t ht => by
    have hpos : 0 < √(t + δ) := Real.sqrt_pos.mpr (by linarith [spectrum_nonneg_of_nonneg ha_nn ht, hδk])
    exact ((continuousAt_id.add continuousAt_const).sqrt.inv₀ hpos.ne').continuousWithinAt
  have hid : cfc (fun t : ℝ => t) a = a := cfc_id ℝ a
  have hVU : ((cfc g a).comp T.adj).comp (T.comp (cfc g a)) = cfc (fun t : ℝ => t / (t + δ)) a := by
    change cfc g a * a * cfc g a = _
    conv_lhs => arg 1; arg 2; rw [← hid]
    rw [← cfc_mul g (fun t => t) a hg_cont continuousOn_id,
        ← cfc_mul (fun t => g t * t) g a (hg_cont.mul continuousOn_id) hg_cont]
    refine cfc_congr fun t ht => ?_
    have htd : 0 < t + δ := by linarith [spectrum_nonneg_of_nonneg ha_nn ht, hδk]
    dsimp only [g]; field_simp [(Real.sqrt_pos.mpr htd).ne']; rw [Real.sq_sqrt htd.le]
  have hprod : ((cfc g a).comp T.adj).comp (T.comp (cfc g a)) * a - a =
      cfc (fun t : ℝ => (t / (t + δ)) * t - t) a := by
    rw [hVU]
    conv_lhs => arg 1; arg 2; rw [← hid]
    conv_lhs => arg 2; rw [← hid]
    have hqcont : ContinuousOn (fun t : ℝ => t / (t + δ)) (spectrum ℝ a) := fun t ht =>
      (continuousAt_id.div (continuousAt_id.add continuousAt_const)
        (show t + δ ≠ 0 by linarith [spectrum_nonneg_of_nonneg ha_nn ht, hδk])).continuousWithinAt
    rw [← cfc_mul (fun t => t / (t + δ)) (fun t => t) a hqcont continuousOn_id,
        ← cfc_sub (fun t => t / (t + δ) * t) (fun t => t) a (hqcont.mul continuousOn_id) continuousOn_id]
  rw [hprod]
  refine norm_cfc_le hδk.le fun t ht => ?_
  have htnn : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nn ht
  have htd : 0 < t + δ := by linarith [hδk]
  have heq : (t / (t + δ)) * t - t = -(t * δ / (t + δ)) := by field_simp; ring
  rw [heq, norm_neg, Real.norm_of_nonneg (by positivity), div_le_iff₀ htd]
  nlinarith [hδk]

/-- **Polar decomposition unitary** (Lance Prop. 1.3 / Thm. 3.2):
if `T : Adjointable B F₁ F₂` has dense range and `T.adj` has dense range, then `F₁ ≃_u F₂`
via the strong limit of `U_k = T (T* T + 1/(k+1))^{-1/2}`. -/
noncomputable def unitaryOfDenseRange (T : Adjointable B F₁ F₂)
    (hT : Dense (Set.range T)) (hTadj : Dense (Set.range T.adj)) :
    AdjointableEquiv B F₁ F₂ := by
  let a : Adjointable B F₁ F₁ := T.adj.comp T
  have ha_nn : 0 ≤ a := adj_comp_self_nonneg T
  let δ : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)⁻¹
  have hδpos : ∀ k, 0 < δ k := fun k => by positivity
  let g : ℕ → ℝ → ℝ := fun k t => (√(t + δ k))⁻¹
  have hg_cont : ∀ k, ContinuousOn (g k) (spectrum ℝ a) := fun k t ht => by
    have htnn : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nn ht
    have hpos : 0 < √(t + δ k) := Real.sqrt_pos.mpr (by linarith [hδpos k])
    exact ((continuousAt_id.add continuousAt_const).sqrt.inv₀ hpos.ne').continuousWithinAt
  have hg_sa : ∀ k, star (cfc (g k) a) = cfc (g k) a := fun k =>
    (cfc_nonneg fun t ht => inv_nonneg.mpr (Real.sqrt_nonneg _)).isSelfAdjoint.star_eq
  let Useq : ℕ → Adjointable B F₁ F₂ := fun k => T.comp (cfc (g k) a)
  let Vseq : ℕ → Adjointable B F₂ F₁ := fun k => (cfc (g k) a).comp T.adj
  have hVeq : ∀ k, Vseq k = (Useq k).adj := fun k => by
    change (cfc (g k) a).comp T.adj = (T.comp (cfc (g k) a)).adj
    rw [Adjointable.adj_comp]
    congr 1; exact (hg_sa k).symm
  -- Uniform norm bound: ‖U_k‖ ≤ 1 and ‖V_k‖ ≤ 1.
  have hU_norm : ∀ k, ‖Useq k‖ ≤ 1 := fun k => by
    have hsq : ‖Useq k‖ ^ 2 ≤ 1 := by
      have h1 : ‖Useq k‖ ^ 2 = ‖(Useq k).adj.comp (Useq k)‖ := by
        rw [Adjointable.norm_adj_comp_self, sq]
      rw [h1]
      have hprod : (Useq k).adj.comp (Useq k) = cfc (fun t : ℝ => t / (t + δ k)) a := by
        change (cfc (g k) a).adj.comp (T.adj.comp (T.comp (cfc (g k) a))) = _
        rw [show (cfc (g k) a).adj = cfc (g k) a from hg_sa k]
        change cfc (g k) a * a * cfc (g k) a = cfc (fun t : ℝ => t / (t + δ k)) a
        have hid : cfc (fun t : ℝ => t) a = a := cfc_id ℝ a
        conv_lhs => arg 1; arg 2; rw [← hid]
        rw [← cfc_mul (g k) (fun t => t) a (hg_cont k) continuousOn_id,
            ← cfc_mul (fun t => g k t * t) (g k) a ((hg_cont k).mul continuousOn_id) (hg_cont k)]
        refine cfc_congr fun t ht => ?_
        have htnn : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nn ht
        have htd : 0 < t + δ k := by linarith [hδpos k]
        dsimp only [g]
        field_simp [(Real.sqrt_pos.mpr htd).ne']
        rw [Real.sq_sqrt htd.le]
      rw [hprod]
      refine norm_cfc_le zero_le_one (fun t ht => ?_)
      have htnn : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nn ht
      have htd : 0 < t + δ k := by linarith [hδpos k]
      rw [Real.norm_of_nonneg (div_nonneg htnn htd.le), div_le_one htd]
      linarith [hδpos k]
    nlinarith [norm_nonneg (Useq k)]
  have hV_norm : ∀ k, ‖Vseq k‖ ≤ 1 := fun k => by
    rw [hVeq, Adjointable.norm_adj]; exact hU_norm k
  -- Density of range a = range (T* T) in F₁.
  have ha_dense : Dense (Set.range a) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨y, rfl⟩, hdy⟩ := Metric.mem_closure_iff.mp (hTadj x) (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨z, rfl⟩, hdz⟩ :=
      Metric.mem_closure_iff.mp (hT y) (ε / (2 * (‖T.adj‖ + 1))) (div_pos hε (by positivity))
    refine ⟨a z, ⟨z, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    calc ‖x - T.adj (T z)‖
        = ‖(x - T.adj y) + T.adj (y - T z)‖ := by rw [T.adj.map_sub]; congr 1; abel
      _ ≤ ‖x - T.adj y‖ + ‖T.adj (y - T z)‖ := norm_add_le _ _
      _ ≤ ‖x - T.adj y‖ + ‖T.adj‖ * ‖y - T z‖ := by gcongr; exact Adjointable.opNorm_apply_le _ _
      _ < ε / 2 + ‖T.adj‖ * (ε / (2 * (‖T.adj‖ + 1))) := by
            have h1 : ‖x - T.adj y‖ < ε / 2 := by simpa [dist_eq_norm] using hdy
            have h2 : ‖y - T z‖ < ε / (2 * (‖T.adj‖ + 1)) := by simpa [dist_eq_norm] using hdz
            have h3 : ‖T.adj‖ * ‖y - T z‖ ≤ ‖T.adj‖ * (ε / (2 * (‖T.adj‖ + 1))) := by gcongr
            linarith
      _ ≤ ε / 2 + ε / 2 := by
            have : ‖T.adj‖ * (ε / (2 * (‖T.adj‖ + 1))) ≤ ε / 2 := by
              rw [show ε / (2 * (‖T.adj‖ + 1)) = (ε / 2) / (‖T.adj‖ + 1) by field_simp,
                mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [norm_nonneg T.adj, hε]
            linarith
      _ = ε := add_halves ε
  -- Bound on ‖(g_k(a) - g_m(a)) * a‖ ≤ √(δ k) + √(δ m).
  have hdiff_a : ∀ k m, ‖(cfc (g k) a - cfc (g m) a) * a‖ ≤ √(δ k) + √(δ m) := fun k m => by
    have hid : cfc (fun t : ℝ => t) a = a := cfc_id ℝ a
    have heq : (cfc (g k) a - cfc (g m) a) * a =
        cfc (fun t : ℝ => (t / √(t + δ k) - √t) - (t / √(t + δ m) - √t)) a := by
      rw [← cfc_sub (g k) (g m) a (hg_cont k) (hg_cont m)]
      conv_lhs => arg 2; rw [← hid]
      rw [← cfc_mul (fun t => g k t - g m t) (fun t => t) a
        ((hg_cont k).sub (hg_cont m)) continuousOn_id]
      refine cfc_congr fun t _ => ?_
      dsimp only [g]; ring
    rw [heq]
    refine norm_cfc_le (by positivity) fun t ht => ?_
    have htnn : 0 ≤ t := spectrum_nonneg_of_nonneg ha_nn ht
    calc ‖(t / √(t + δ k) - √t) - (t / √(t + δ m) - √t)‖
        = |(t / √(t + δ k) - √t) - (t / √(t + δ m) - √t)| := rfl
      _ ≤ |t / √(t + δ k) - √t| + |t / √(t + δ m) - √t| := abs_sub _ _
      _ = |√t - t / √(t + δ k)| + |√t - t / √(t + δ m)| := by rw [abs_sub_comm, abs_sub_comm (t / _)]
      _ ≤ √(δ k) + √(δ m) := add_le_add (abs_sqrt_sub_div_sqrt_le htnn (hδpos k))
          (abs_sqrt_sub_div_sqrt_le htnn (hδpos m))
  have hsqrt_δ_tend : Filter.Tendsto (fun k => √(δ k)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto δ Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => by simp [δ, one_div, Nat.cast_add, Nat.cast_one]
    simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp h1
  -- Cauchy on all x ∈ F₁ for Useq.
  have hU_cauchy : ∀ x : F₁, CauchySeq fun k => Useq k x := fun x => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨_, ⟨z, rfl⟩, hdz⟩ := Metric.mem_closure_iff.mp (ha_dense x) (ε / 3) (by linarith)
    have ht := Metric.tendsto_atTop.mp hsqrt_δ_tend
      (ε / (6 * (‖T‖ + 1) * (‖z‖ + 1))) (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := ht
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq_norm]
    have hdk : √(δ k) < ε / (6 * (‖T‖ + 1) * (‖z‖ + 1)) := by
      simpa [dist_zero_right, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hN k hk
    have hdm : √(δ m) < ε / (6 * (‖T‖ + 1) * (‖z‖ + 1)) := by
      simpa [dist_zero_right, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hN m hm
    have hmid : ‖(Useq k - Useq m) (a z)‖ < ε / 3 := by
      have heq : (Useq k - Useq m) (a z) = T (((cfc (g k) a - cfc (g m) a) * a) z) := by
        change T (cfc (g k) a (a z)) - T (cfc (g m) a (a z)) = _
        rw [← T.map_sub]; rfl
      rw [heq]
      calc ‖T (((cfc (g k) a - cfc (g m) a) * a) z)‖
          ≤ ‖T‖ * ‖((cfc (g k) a - cfc (g m) a) * a) z‖ := Adjointable.opNorm_apply_le _ _
        _ ≤ ‖T‖ * (‖(cfc (g k) a - cfc (g m) a) * a‖ * ‖z‖) := by
              gcongr; exact Adjointable.opNorm_apply_le _ _
        _ ≤ ‖T‖ * ((√(δ k) + √(δ m)) * ‖z‖) := by gcongr; exact hdiff_a k m
        _ < (‖T‖ + 1) * ((2 * (ε / (6 * (‖T‖ + 1) * (‖z‖ + 1)))) * (‖z‖ + 1)) := by
              have hsum : √(δ k) + √(δ m) < 2 * (ε / (6 * (‖T‖ + 1) * (‖z‖ + 1))) := by linarith
              calc ‖T‖ * ((√(δ k) + √(δ m)) * ‖z‖)
                  ≤ (‖T‖ + 1) * ((√(δ k) + √(δ m)) * (‖z‖ + 1)) := by gcongr <;> linarith
                _ < (‖T‖ + 1) * ((2 * (ε / (6 * (‖T‖ + 1) * (‖z‖ + 1)))) * (‖z‖ + 1)) := by
                    gcongr
        _ = ε / 3 := by field_simp; ring
    have hxz : ‖x - a z‖ < ε / 3 := by simpa [dist_eq_norm] using hdz
    calc ‖Useq k x - Useq m x‖
        = ‖Useq k (x - a z) + (Useq k - Useq m) (a z) + Useq m (a z - x)‖ := by
            simp only [Adjointable.map_sub, Adjointable.sub_apply]; abel_nf
      _ ≤ ‖Useq k (x - a z)‖ + ‖(Useq k - Useq m) (a z)‖ + ‖Useq m (a z - x)‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 1 * ‖x - a z‖ + ‖(Useq k - Useq m) (a z)‖ + 1 * ‖x - a z‖ := by
            refine add_le_add (add_le_add ?_ le_rfl) ?_
            · exact (Adjointable.opNorm_apply_le _ _).trans
                (mul_le_mul_of_nonneg_right (hU_norm k) (norm_nonneg _))
            · rw [← norm_sub_rev (a z) x]
              exact (Adjointable.opNorm_apply_le _ _).trans
                (mul_le_mul_of_nonneg_right (hU_norm m) (norm_nonneg _))
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  -- Cauchy on all y ∈ F₂ for Vseq.
  have hV_cauchy : ∀ y : F₂, CauchySeq fun k => Vseq k y := fun y => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨_, ⟨z, rfl⟩, hdz⟩ := Metric.mem_closure_iff.mp (hT y) (ε / 3) (by linarith)
    have ht := Metric.tendsto_atTop.mp hsqrt_δ_tend
      (ε / (6 * (‖z‖ + 1))) (div_pos hε (by positivity))
    obtain ⟨N, hN⟩ := ht
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq_norm]
    have hdk : √(δ k) < ε / (6 * (‖z‖ + 1)) := by
      simpa [dist_zero_right, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hN k hk
    have hdm : √(δ m) < ε / (6 * (‖z‖ + 1)) := by
      simpa [dist_zero_right, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hN m hm
    have hmid : ‖(Vseq k - Vseq m) (T z)‖ < ε / 3 := by
      have heq : (Vseq k - Vseq m) (T z) = ((cfc (g k) a - cfc (g m) a) * a) z := rfl
      rw [heq]
      calc ‖((cfc (g k) a - cfc (g m) a) * a) z‖
          ≤ ‖(cfc (g k) a - cfc (g m) a) * a‖ * ‖z‖ := Adjointable.opNorm_apply_le _ _
        _ ≤ (√(δ k) + √(δ m)) * ‖z‖ := by gcongr; exact hdiff_a k m
        _ < (2 * (ε / (6 * (‖z‖ + 1)))) * (‖z‖ + 1) := by
              calc (√(δ k) + √(δ m)) * ‖z‖
                  ≤ (√(δ k) + √(δ m)) * (‖z‖ + 1) := by gcongr; linarith
                _ < (2 * (ε / (6 * (‖z‖ + 1)))) * (‖z‖ + 1) := by gcongr; linarith
        _ = ε / 3 := by field_simp; ring
    have hyz : ‖y - T z‖ < ε / 3 := by simpa [dist_eq_norm] using hdz
    calc ‖Vseq k y - Vseq m y‖
        = ‖Vseq k (y - T z) + (Vseq k - Vseq m) (T z) + Vseq m (T z - y)‖ := by
            simp only [Adjointable.map_sub, Adjointable.sub_apply]; abel_nf
      _ ≤ ‖Vseq k (y - T z)‖ + ‖(Vseq k - Vseq m) (T z)‖ + ‖Vseq m (T z - y)‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 1 * ‖y - T z‖ + ‖(Vseq k - Vseq m) (T z)‖ + 1 * ‖y - T z‖ := by
            refine add_le_add (add_le_add ?_ le_rfl) ?_
            · exact (Adjointable.opNorm_apply_le _ _).trans
                (mul_le_mul_of_nonneg_right (hV_norm k) (norm_nonneg _))
            · rw [← norm_sub_rev (T z) y]
              exact (Adjointable.opNorm_apply_le _ _).trans
                (mul_le_mul_of_nonneg_right (hV_norm m) (norm_nonneg _))
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  choose Ufun hU_tend using fun x => cauchySeq_tendsto_of_complete (hU_cauchy x)
  choose Vfun hV_tend using fun y => cauchySeq_tendsto_of_complete (hV_cauchy y)
  let U : Adjointable B F₁ F₂ :=
    { toFun := Ufun
      adjointFun := Vfun
      inner_map_left := fun x y => by
        have h1 : Filter.Tendsto (fun k => innerR B (Useq k x) y) Filter.atTop
            (nhds (innerR B (Ufun x) y)) :=
          (continuous_innerR (B := B)).continuousAt.tendsto.comp
            ((hU_tend x).prodMk_nhds tendsto_const_nhds)
        have h2 : Filter.Tendsto (fun k => innerR B x (Vseq k y)) Filter.atTop
            (nhds (innerR B x (Vfun y))) :=
          (continuous_innerR (B := B)).continuousAt.tendsto.comp
            (tendsto_const_nhds.prodMk_nhds (hV_tend y))
        have heq : (fun k => innerR B (Useq k x) y) = fun k => innerR B x (Vseq k y) :=
          funext fun k => by
            rw [(Useq k).inner_map_left]
            exact congrArg (innerR B x) (congrArg (fun S : Adjointable B F₂ F₁ => S y) (hVeq k).symm)
        exact tendsto_nhds_unique h1 (heq ▸ h2) }
  have hU_isom : ∀ x : F₁, ‖U x‖ ≤ ‖x‖ := fun x =>
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hU_tend x))
      (Filter.Eventually.of_forall fun k =>
        (Adjointable.opNorm_apply_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hU_norm k)))
  have hV_isom : ∀ y : F₂, ‖U.adj y‖ ≤ ‖y‖ := fun y =>
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hV_tend y))
      (Filter.Eventually.of_forall fun k =>
        (Adjointable.opNorm_apply_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hV_norm k)))
  -- Check U* U = 1 on dense range a.
  have hVU_on_a : ∀ z : F₁, U.adj (U (a z)) = a z := fun z => by
    have hnorm_tend : Filter.Tendsto (fun k => ‖(Vseq k).comp (Useq k) * a - a‖)
        Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => norm_nonneg _) (fun k => polar_left_inv_bound T k (hδpos k))
        (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => by simp [one_div, Nat.cast_add, Nat.cast_one])
    have hVUtend : Filter.Tendsto (fun k => Vseq k (Useq k (a z))) Filter.atTop (nhds (a z)) := by
      rw [Metric.tendsto_atTop] at hnorm_tend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hnorm_tend (ε / (‖z‖ + 1)) (div_pos hε (by positivity))
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hle := Adjointable.opNorm_apply_le ((Vseq k).comp (Useq k) * a - a) z
      have hbd : ‖(Vseq k).comp (Useq k) * a - a‖ < ε / (‖z‖ + 1) := by
        have h := hN k hk
        rwa [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h
      calc ‖Vseq k (Useq k (a z)) - a z‖
          = ‖((Vseq k).comp (Useq k) * a - a) z‖ := by
              simp [Adjointable.sub_apply, Adjointable.mul_apply, Adjointable.comp_apply]
        _ ≤ ‖(Vseq k).comp (Useq k) * a - a‖ * ‖z‖ := hle
        _ ≤ (ε / (‖z‖ + 1)) * ‖z‖ := by gcongr
        _ < (ε / (‖z‖ + 1)) * (‖z‖ + 1) := by gcongr; linarith
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hVUtend2 : Filter.Tendsto (fun k => Vseq k (Useq k (a z))) Filter.atTop
        (nhds (U.adj (U (a z)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hU_tend (a z)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hV_tend (U (a z))) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun k hk => ?_⟩
      rw [dist_eq_norm]
      calc ‖Vseq k (Useq k (a z)) - Vfun (U (a z))‖
          = ‖Vseq k (Useq k (a z) - U (a z)) + (Vseq k (U (a z)) - Vfun (U (a z)))‖ := by
              rw [Adjointable.map_sub]; abel_nf
        _ ≤ ‖Vseq k (Useq k (a z) - U (a z))‖ + ‖Vseq k (U (a z)) - Vfun (U (a z))‖ :=
              norm_add_le _ _
        _ ≤ 1 * ‖Useq k (a z) - U (a z)‖ + ‖Vseq k (U (a z)) - Vfun (U (a z))‖ := by
              gcongr; exact (Adjointable.opNorm_apply_le _ _).trans
                (mul_le_mul_of_nonneg_right (hV_norm k) (norm_nonneg _))
        _ < 1 * (ε / 2) + ε / 2 := add_lt_add
              (by have := hN₁ k (le_trans (le_max_left _ _) hk); rw [dist_eq_norm] at this; linarith)
              (by simpa [dist_eq_norm] using hN₂ k (le_trans (le_max_right _ _) hk))
        _ = ε := by ring
    exact tendsto_nhds_unique hVUtend2 hVUtend
  -- Check U U* = 1 on dense range T.
  have hUV_on_T : ∀ z : F₁, U (U.adj (T z)) = T z := fun z => by
    let err : ℕ → ℝ := fun k => ‖(Useq k).comp ((Vseq k).comp T) - T‖
    have hnorm_tend : Filter.Tendsto err Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => norm_nonneg _) (fun k => polar_right_inv_tendsto T k (hδpos k))
        hsqrt_δ_tend
    have hUVtend : Filter.Tendsto (fun k => Useq k (Vseq k (T z))) Filter.atTop (nhds (T z)) := by
      rw [Metric.tendsto_atTop] at hnorm_tend ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hnorm_tend (ε / (‖z‖ + 1)) (div_pos hε (by positivity))
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq_norm]
      have hbd : err k < ε / (‖z‖ + 1) := by
        have h : dist (err k) 0 < ε / (‖z‖ + 1) := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
        exact h
      calc ‖Useq k (Vseq k (T z)) - T z‖
          = ‖((Useq k).comp ((Vseq k).comp T) - T) z‖ := by
              simp [Adjointable.sub_apply, Adjointable.comp_apply]
        _ ≤ err k * ‖z‖ := Adjointable.opNorm_apply_le _ _
        _ ≤ (ε / (‖z‖ + 1)) * ‖z‖ := by gcongr
        _ < (ε / (‖z‖ + 1)) * (‖z‖ + 1) := by gcongr; linarith
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hUVtend2 : Filter.Tendsto (fun k => Useq k (Vseq k (T z))) Filter.atTop
        (nhds (U (U.adj (T z)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hV_tend (T z)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hU_tend (U.adj (T z))) (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun k hk => ?_⟩
      rw [dist_eq_norm]
      calc ‖Useq k (Vseq k (T z)) - Ufun (U.adj (T z))‖
          = ‖Useq k (Vseq k (T z) - U.adj (T z)) + (Useq k (U.adj (T z)) - Ufun (U.adj (T z)))‖ := by
              rw [Adjointable.map_sub]; abel_nf
        _ ≤ ‖Useq k (Vseq k (T z) - U.adj (T z))‖ + ‖Useq k (U.adj (T z)) - Ufun (U.adj (T z))‖ :=
              norm_add_le _ _
        _ ≤ 1 * ‖Vseq k (T z) - U.adj (T z)‖ + ‖Useq k (U.adj (T z)) - Ufun (U.adj (T z))‖ := by
              gcongr; exact (Adjointable.opNorm_apply_le _ _).trans
                (mul_le_mul_of_nonneg_right (hU_norm k) (norm_nonneg _))
        _ < 1 * (ε / 2) + ε / 2 := add_lt_add
              (by have h := hN₁ k (le_trans (le_max_left _ _) hk); rw [dist_eq_norm] at h; change ‖Vseq k (T z) - Vfun (T z)‖ < ε / 2 at h; change 1 * ‖Vseq k (T z) - Vfun (T z)‖ < 1 * (ε / 2); linarith)
              (by simpa [dist_eq_norm] using hN₂ k (le_trans (le_max_right _ _) hk))
        _ = ε := by ring
    exact tendsto_nhds_unique hUVtend2 hUVtend
  refine ⟨U, Adjointable.ext fun x => ?_, Adjointable.ext fun y => ?_⟩
  · have heq : (U.adj.comp U).toCLM x = (Adjointable.id B F₁).toCLM x := by
      have hcl : IsClosed { x : F₁ | (U.adj.comp U).toCLM x = (Adjointable.id B F₁).toCLM x } :=
        isClosed_eq (U.adj.comp U).toCLM.continuous (Adjointable.id B F₁).toCLM.continuous
      exact closure_minimal (by rintro _ ⟨z, rfl⟩; simpa [Adjointable.toCLM_apply] using hVU_on_a z)
        hcl (ha_dense x)
    simpa [Adjointable.toCLM_apply] using heq
  · have heq : (U.comp U.adj).toCLM y = (Adjointable.id B F₂).toCLM y := by
      have hcl : IsClosed { y : F₂ | (U.comp U.adj).toCLM y = (Adjointable.id B F₂).toCLM y } :=
        isClosed_eq (U.comp U.adj).toCLM.continuous (Adjointable.id B F₂).toCLM.continuous
      exact closure_minimal (by rintro _ ⟨z, rfl⟩; simpa [Adjointable.toCLM_apply] using hUV_on_T z)
        hcl (hT y)
    simpa [Adjointable.toCLM_apply] using heq

end Polar

/-! ### Kasparov's stabilization theorem -/

section KasparovStab

variable {B E : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [CompleteSpace E]

/-- **Kasparov's Stabilization Theorem** (Kasparov 1980 Thm. 2 / Lance Thm. 6.2):
for any (possibly non-unital) C*-algebra `B` and any countably generated complete right Hilbert
`B`-module `E`, `E ⊕ ℋ_B ≃_u ℋ_B`. -/
noncomputable def kasparov_stabilization (hE : CountablyGenerated B E) :
    AdjointableEquiv B (DirectSumMod B E (StdHilbert B)) (StdHilbert B) := by
  let g := hE.choose
  have hg_dense : Dense (Submodule.span ℂ { y : E | ∃ (n : ℕ) (b : B), y = rsmul (g n) b } : Set E) :=
    hE.choose_spec
  -- Normalize generators so ‖x_k‖ ≤ 1, repeating every generator infinitely often via Nat.unpair.
  let xnorm : ℕ → E := fun n => (((‖g n‖ + 1)⁻¹ : ℝ) : ℂ) • g n
  have hx_le : ∀ n, ‖xnorm n‖ ≤ 1 := fun n => by
    calc ‖xnorm n‖ = ‖(((‖g n‖ + 1)⁻¹ : ℝ) : ℂ)‖ * ‖g n‖ := norm_smul _ _
      _ = (‖g n‖ + 1)⁻¹ * ‖g n‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (‖g n‖ + 1)⁻¹ * (‖g n‖ + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let x : ℕ → E := fun k => xnorm k.unpair.1
  have hx_le' : ∀ k, ‖x k‖ ≤ 1 := fun k => hx_le _
  let w₁ : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ (k + 1)
  let w₂ : ℕ → ℝ := fun k => (4 : ℝ)⁻¹ ^ (k + 1)
  have hw₁_pos : ∀ k, 0 < w₁ k := fun k => by positivity
  have hw₂_pos : ∀ k, 0 < w₂ k := fun k => by positivity
  have hw₁_sum : Summable w₁ := by
    have := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    exact (this.mul_left (2⁻¹ : ℝ)).congr fun k => by dsimp only [w₁]; ring
  have hsum_E : ∀ b : StdHilbert B, Summable fun k => ((w₁ k : ℝ) : ℂ) • rsmul (x k) (b.seq k) := by
    intro b
    refine Summable.of_norm_bounded (hw₁_sum.mul_right ‖b‖) fun k => ?_
    calc ‖((w₁ k : ℝ) : ℂ) • rsmul (x k) (b.seq k)‖
        = w₁ k * ‖rsmul (x k) (b.seq k)‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw₁_pos k).le]
      _ ≤ w₁ k * (‖x k‖ * ‖b.seq k‖) := by gcongr; exact norm_rsmul_le _ _
      _ ≤ w₁ k * (1 * ‖b‖) := by gcongr; exact hx_le' k; exact StdHilbert.norm_seq_le_norm b k
      _ = w₁ k * ‖b‖ := by ring
  have hsum_H : ∀ b : StdHilbert B, Summable fun k => star (w₂ k • b.seq k) * (w₂ k • b.seq k) := by
    intro b
    have hgeo : Summable fun k => ((4 : ℝ)⁻¹ ^ 2) ^ (k + 1) :=
      ((summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (4⁻¹ : ℝ) ^ 2) (by norm_num)).mul_left ((4 : ℝ)⁻¹ ^ 2)).congr
        fun k => by ring
    refine Summable.of_norm_bounded (hgeo.mul_right (‖b‖ ^ 2)) fun k => ?_
    calc ‖star (w₂ k • b.seq k) * (w₂ k • b.seq k)‖
        = ‖w₂ k • b.seq k‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
      _ = (w₂ k * ‖b.seq k‖) ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (hw₂_pos k).le]
      _ = ((4 : ℝ)⁻¹ ^ 2) ^ (k + 1) * ‖b.seq k‖ ^ 2 := by
            dsimp only [w₂]; rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
      _ ≤ ((4 : ℝ)⁻¹ ^ 2) ^ (k + 1) * ‖b‖ ^ 2 := by
            gcongr; exact StdHilbert.norm_seq_le_norm b k
  have hsum_adj : ∀ (y : E) (c : StdHilbert B),
      Summable fun k =>
        star (((w₁ k : ℝ) : ℂ) • innerR B (x k) y + ((w₂ k : ℝ) : ℂ) • c.seq k) *
             (((w₁ k : ℝ) : ℂ) • innerR B (x k) y + ((w₂ k : ℝ) : ℂ) • c.seq k) := by
    intro y c
    have hgeo : Summable fun k => ((2 : ℝ)⁻¹ ^ 2) ^ (k + 1) :=
      ((summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ 2) (by norm_num)).mul_left ((2 : ℝ)⁻¹ ^ 2)).congr
        fun k => by ring
    refine Summable.of_norm_bounded (hgeo.mul_right ((‖y‖ + ‖c‖) ^ 2)) fun k => ?_
    rw [CStarRing.norm_star_mul_self, ← sq]
    have hle : ‖((w₁ k : ℝ) : ℂ) • innerR B (x k) y + ((w₂ k : ℝ) : ℂ) • c.seq k‖ ≤
        w₁ k * (‖y‖ + ‖c‖) := by
      have hw₂_le : w₂ k ≤ w₁ k := by
        dsimp only [w₁, w₂]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc ‖((w₁ k : ℝ) : ℂ) • innerR B (x k) y + ((w₂ k : ℝ) : ℂ) • c.seq k‖
          ≤ ‖((w₁ k : ℝ) : ℂ) • innerR B (x k) y‖ + ‖((w₂ k : ℝ) : ℂ) • c.seq k‖ := norm_add_le _ _
        _ = w₁ k * ‖innerR B (x k) y‖ + w₂ k * ‖c.seq k‖ := by
              rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (hw₁_pos k).le, Real.norm_of_nonneg (hw₂_pos k).le]
        _ ≤ w₁ k * (‖x k‖ * ‖y‖) + w₁ k * ‖c‖ := by
              gcongr
              · exact norm_innerR_le (B := B) _ _
              · exact StdHilbert.norm_seq_le_norm c k
        _ ≤ w₁ k * (1 * ‖y‖) + w₁ k * ‖c‖ := by gcongr; exact hx_le' k
        _ = w₁ k * (‖y‖ + ‖c‖) := by ring
    calc ‖((w₁ k : ℝ) : ℂ) • innerR B (x k) y + ((w₂ k : ℝ) : ℂ) • c.seq k‖ ^ 2
        ≤ (w₁ k * (‖y‖ + ‖c‖)) ^ 2 := by gcongr
      _ = ((2 : ℝ)⁻¹ ^ 2) ^ (k + 1) * (‖y‖ + ‖c‖) ^ 2 := by
            dsimp only [w₁]; rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
  let T : Adjointable B (StdHilbert B) (DirectSumMod B E (StdHilbert B)) :=
    { toFun := fun b => (WithCStarModule.equiv Bᵐᵒᵖ (E × StdHilbert B)).symm
        (∑' k, ((w₁ k : ℝ) : ℂ) • rsmul (x k) (b.seq k),
         ⟨fun k => ((w₂ k : ℝ) : ℂ) • b.seq k, by
           simpa [Complex.coe_smul] using hsum_H b⟩)
      adjointFun := fun p =>
        ⟨fun k => ((w₁ k : ℝ) : ℂ) • innerR B (x k) p.fst + ((w₂ k : ℝ) : ℂ) • p.snd.seq k,
         hsum_adj p.fst p.snd⟩
      inner_map_left := fun b p => by
        simp only [innerR, WithCStarModule.prod_inner, MulOpposite.unop_add]
        have h1 : innerR B (∑' k, ((w₁ k : ℝ) : ℂ) • rsmul (x k) (b.seq k)) p.fst =
            ∑' k, star (b.seq k) * (((w₁ k : ℝ) : ℂ) • innerR B (x k) p.fst) := by
          have hlin : Continuous fun y : E => innerR B y p.fst :=
            (continuous_innerR (B := B)).comp (continuous_id.prodMk continuous_const)
          have hs := (hsum_E b).hasSum.map
            (AddMonoidHom.mk' (fun y : E => innerR B y p.fst) fun y₁ y₂ => innerR_add_left y₁ y₂ p.fst) hlin
          refine hs.tsum_eq.symm.trans (tsum_congr fun k => ?_)
          change innerR B (((w₁ k : ℝ) : ℂ) • rsmul (x k) (b.seq k)) p.fst = _
          rw [innerR_smul_left, innerR_rsmul_left, Complex.star_def,
            Complex.conj_ofReal, mul_smul_comm, Complex.coe_smul]
        have h2 : innerR B (⟨fun k => ((w₂ k : ℝ) : ℂ) • b.seq k,
            by simpa [Complex.coe_smul] using hsum_H b⟩ : StdHilbert B) p.snd =
            ∑' k, star (b.seq k) * (((w₂ k : ℝ) : ℂ) • p.snd.seq k) := by
          rw [StdHilbert.innerR_eq]
          exact tsum_congr fun k => by
            simp [star_smul, smul_mul_assoc, mul_smul_comm]
        have hs1 : Summable fun k => star (b.seq k) * (((w₁ k : ℝ) : ℂ) • innerR B (x k) p.fst) := by
          refine Summable.of_norm_bounded (hw₁_sum.mul_right (‖b‖ * ‖p.fst‖)) fun k => ?_
          calc ‖star (b.seq k) * (((w₁ k : ℝ) : ℂ) • innerR B (x k) p.fst)‖
              ≤ ‖b.seq k‖ * (w₁ k * ‖innerR B (x k) p.fst‖) := by
                  rw [← norm_star (b.seq k)]
                  refine (norm_mul_le _ _).trans_eq ?_
                  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw₁_pos k).le]
            _ ≤ ‖b‖ * (w₁ k * (‖x k‖ * ‖p.fst‖)) := by
                  gcongr
                  · exact StdHilbert.norm_seq_le_norm b k
                  · exact norm_innerR_le (B := B) _ _
            _ ≤ ‖b‖ * (w₁ k * (1 * ‖p.fst‖)) := by gcongr; exact hx_le' k
            _ = w₁ k * (‖b‖ * ‖p.fst‖) := by ring
        have hs2 : Summable fun k => star (b.seq k) * (((w₂ k : ℝ) : ℂ) • p.snd.seq k) := by
          have hs_pair := StdHilbert.summable_inner_pair
            (⟨fun k => ((w₂ k : ℝ) : ℂ) • b.seq k, by simpa [Complex.coe_smul] using hsum_H b⟩) p.snd
          exact hs_pair.congr fun k => by
            simp [star_smul, smul_mul_assoc, mul_smul_comm]
        change innerR B (∑' k, ((w₁ k : ℝ) : ℂ) • rsmul (x k) (b.seq k)) p.fst +
            innerR B (⟨fun k => ((w₂ k : ℝ) : ℂ) • b.seq k, _⟩ : StdHilbert B) p.snd =
          ∑' k, star (b.seq k) *
            (((w₁ k : ℝ) : ℂ) • innerR B (x k) p.fst + ((w₂ k : ℝ) : ℂ) • p.snd.seq k)
        rw [h1, h2, ← hs1.tsum_add hs2]
        exact tsum_congr fun k => (mul_add _ _ _).symm }
  -- Density of range T in E ⊕ ℋ_B.
  have hT_dense : Dense (Set.range T) := by
    let C := closure (Set.range T)
    have hC_add : ∀ {p q}, p ∈ C → q ∈ C → p + q ∈ C := fun hp hq => by
      have hsub : (fun r : _ × _ => r.1 + r.2) '' (Set.range T ×ˢ Set.range T) ⊆ Set.range T := by
        rintro _ ⟨⟨_, _⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩; exact ⟨a + b, T.map_add a b⟩
      exact closure_minimal (hsub.trans subset_closure) isClosed_closure
        (image_closure_subset_closure_image continuous_add
          (⟨(_, _), by rw [closure_prod_eq]; exact ⟨hp, hq⟩, rfl⟩))
    have hC_sub : ∀ {p q}, p ∈ C → q ∈ C → p - q ∈ C := fun hp hq => by
      have hsub : (fun r : _ × _ => r.1 - r.2) '' (Set.range T ×ˢ Set.range T) ⊆ Set.range T := by
        rintro _ ⟨⟨_, _⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩; exact ⟨a - b, T.map_sub a b⟩
      exact closure_minimal (hsub.trans subset_closure) isClosed_closure
        (image_closure_subset_closure_image continuous_sub
          (⟨(_, _), by rw [closure_prod_eq]; exact ⟨hp, hq⟩, rfl⟩))
    have hC_smul : ∀ (c : ℂ) {p}, p ∈ C → c • p ∈ C := fun c {p} hp => by
      have hsub : (fun r => c • r) '' Set.range T ⊆ Set.range T := by
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨c • a, T.map_smul c a⟩
      exact closure_minimal (hsub.trans subset_closure) isClosed_closure
        (image_closure_subset_closure_image (continuous_const_smul c) ⟨_, hp, rfl⟩)
    have hC_zero : (0 : DirectSumMod B E (StdHilbert B)) ∈ C := subset_closure ⟨0, T.map_zero⟩
    -- Step 1: (xnorm n ⬝ b, 0) ∈ C for all n, b.
    have hinl_gen : ∀ (n : ℕ) (b : B), inlOp B E (StdHilbert B) (rsmul (xnorm n) b) ∈ C := by
      intro n b
      let kseq : ℕ → ℕ := fun j => Nat.pair n j
      let bseq : ℕ → StdHilbert B := fun j =>
        StdHilbert.stdSingle B (kseq j) (MulOpposite.op ((((w₁ (kseq j))⁻¹ : ℝ) : ℂ) • b))
      have htend : Filter.Tendsto (fun j => T (bseq j)) Filter.atTop
          (nhds (inlOp B E (StdHilbert B) (rsmul (xnorm n) b))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hgeo : Filter.Tendsto (fun j => (2 : ℝ)⁻¹ ^ (j + 1) * ‖b‖) Filter.atTop (nhds 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
            (by norm_num : (2⁻¹ : ℝ) < 1)).comp (Filter.tendsto_add_atTop_nat 1)).mul_const ‖b‖
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgeo ε hε
        refine ⟨N, fun j hj => ?_⟩
        rw [dist_eq_norm]
        have hfst : (T (bseq j)).fst = rsmul (xnorm n) b := by
          change ∑' k, ((w₁ k : ℝ) : ℂ) • rsmul (x k) ((bseq j).seq k) = rsmul (xnorm n) b
          rw [tsum_eq_single (kseq j) fun k hk => by
            simp only [bseq, StdHilbert.stdSingle_apply_seq, hk, ite_false, rsmul_zero_right, smul_zero]]
          simp only [bseq, StdHilbert.stdSingle_apply_seq, ite_true, MulOpposite.unop_op,
            rsmul_smul_right, smul_smul]
          have hxk : x (kseq j) = xnorm n := by simp [x, kseq, Nat.unpair_pair]
          have hinv : ((w₁ (kseq j) : ℝ) : ℂ) * (((w₁ (kseq j))⁻¹ : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hw₁_pos _).ne', Complex.ofReal_one]
          rw [hxk, hinv, one_smul]
        have hsnd : (T (bseq j)).snd =
            StdHilbert.stdSingle B (kseq j) (MulOpposite.op ((((2 : ℝ)⁻¹ ^ (kseq j + 1) : ℝ) : ℂ) • b)) := by
          apply StdHilbert.ext; intro k
          change ((w₂ k : ℝ) : ℂ) • (if k = kseq j then (((w₁ (kseq j))⁻¹ : ℝ) : ℂ) • b else 0) = _
          by_cases hk : k = kseq j
          · subst hk
            simp only [ite_true, StdHilbert.stdSingle_apply_seq, MulOpposite.unop_op, smul_smul]
            congr 1
            rw [← Complex.ofReal_mul]; congr 1
            dsimp only [w₁, w₂]
            have : (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by norm_num
            rw [this, mul_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
          · simp [StdHilbert.stdSingle_apply_seq, hk]
        have hdiff_eq : T (bseq j) - inlOp B E (StdHilbert B) (rsmul (xnorm n) b) =
            inrOp B E (StdHilbert B) (T (bseq j)).snd := by
          apply (WithCStarModule.equiv Bᵐᵒᵖ (E × StdHilbert B)).injective
          ext <;> simp [inlOp, inrOp, hfst]
        rw [hdiff_eq]
        have hinr_norm : ‖inrOp B E (StdHilbert B) (T (bseq j)).snd‖ = ‖(T (bseq j)).snd‖ := by
          conv_lhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
          conv_rhs => rw [norm_eq_sqrt_norm_innerR_self (B := B)]
          simp [inrOp, innerR, WithCStarModule.prod_inner]
        rw [hinr_norm, hsnd]
        have hsing : ‖StdHilbert.stdSingle B (kseq j)
            (MulOpposite.op ((((2 : ℝ)⁻¹ ^ (kseq j + 1) : ℝ) : ℂ) • b))‖ ≤
            (2 : ℝ)⁻¹ ^ (kseq j + 1) * ‖b‖ := by
          rw [norm_eq_sqrt_norm_innerR_self (B := B), StdHilbert.innerR_eq,
            tsum_eq_single (kseq j) fun k hk => by simp [StdHilbert.stdSingle_apply_seq, hk]]
          simp only [StdHilbert.stdSingle_apply_seq, ite_true, MulOpposite.unop_op,
            CStarRing.norm_star_mul_self, norm_smul,
            Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (kseq j + 1))]
          rw [Real.sqrt_mul_self (by positivity)]
        have hkge : j ≤ kseq j := Nat.right_le_pair n j
        have hpow_le : (2 : ℝ)⁻¹ ^ (kseq j + 1) ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hlt : (2 : ℝ)⁻¹ ^ (j + 1) * ‖b‖ < ε := by
          simpa [dist_zero_right, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j + 1) * ‖b‖)] using hN j hj
        exact hsing.trans_lt ((mul_le_mul_of_nonneg_right hpow_le (norm_nonneg b)).trans_lt hlt)
      exact isClosed_closure.mem_of_tendsto htend (Filter.Eventually.of_forall fun j =>
        subset_closure ⟨bseq j, rfl⟩)
    -- Step 2: (y, 0) ∈ C for all y ∈ E.
    have hinl_all : ∀ y : E, inlOp B E (StdHilbert B) y ∈ C := by
      have hspan : ∀ y ∈ Submodule.span ℂ { z : E | ∃ (n : ℕ) (b : B), z = rsmul (g n) b },
          inlOp B E (StdHilbert B) y ∈ C := by
        intro y hy
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨n, b, rfl⟩
          have hgn : g n = ((‖g n‖ + 1 : ℝ) : ℂ) • xnorm n := by
            simp only [xnorm, smul_smul, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (by positivity : (‖g n‖ + 1 : ℝ) ≠ 0), Complex.ofReal_one, one_smul]
          rw [hgn, rsmul_smul_left, (inlOp B E (StdHilbert B)).map_smul]
          exact hC_smul _ (hinl_gen n b)
        · rw [(inlOp B E (StdHilbert B)).map_zero]; exact hC_zero
        · intro a b _ _ ha hb; rw [(inlOp B E (StdHilbert B)).map_add]; exact hC_add ha hb
        · intro c a _ ha; rw [(inlOp B E (StdHilbert B)).map_smul]; exact hC_smul c ha
      intro y
      have hcont : Continuous (inlOp B E (StdHilbert B)).toCLM := (inlOp B E (StdHilbert B)).toCLM.continuous
      exact closure_minimal (by rintro _ ⟨z, hz, rfl⟩; exact hspan z hz) isClosed_closure
        (image_closure_subset_closure_image hcont ⟨y, hg_dense y, rfl⟩)
    -- Step 3: (0, e_m ⬝ b) ∈ C for all m, b, hence (0, c) ∈ C for all c ∈ ℋ_B.
    have hinr_gen : ∀ (m : ℕ) (b : B), inrOp B E (StdHilbert B) (StdHilbert.stdSingle B m (MulOpposite.op b)) ∈ C := by
      intro m b
      let bm : StdHilbert B := StdHilbert.stdSingle B m (MulOpposite.op ((((w₂ m)⁻¹ : ℝ) : ℂ) • b))
      have hfst : (T bm).fst = ((w₁ m * (w₂ m)⁻¹ : ℝ) : ℂ) • rsmul (x m) b := by
        change ∑' k, ((w₁ k : ℝ) : ℂ) • rsmul (x k) (bm.seq k) = _
        rw [tsum_eq_single m fun k hk => by
          simp only [bm, StdHilbert.stdSingle_apply_seq, hk, ite_false, rsmul_zero_right, smul_zero]]
        simp [bm, StdHilbert.stdSingle_apply_seq, rsmul_smul_right, smul_smul, Complex.ofReal_mul]
      have hsnd : (T bm).snd = StdHilbert.stdSingle B m (MulOpposite.op b) := by
        apply StdHilbert.ext; intro k
        change ((w₂ k : ℝ) : ℂ) • (if k = m then (((w₂ m)⁻¹ : ℝ) : ℂ) • b else 0) = _
        by_cases hk : k = m
        · subst hk
          simp only [ite_true, StdHilbert.stdSingle_apply_seq, MulOpposite.unop_op, smul_smul]
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hw₂_pos k).ne', Complex.ofReal_one, one_smul]
        · simp [StdHilbert.stdSingle_apply_seq, hk]
      have heq : inrOp B E (StdHilbert B) (StdHilbert.stdSingle B m (MulOpposite.op b)) =
          T bm - inlOp B E (StdHilbert B) (T bm).fst := by
        apply (WithCStarModule.equiv Bᵐᵒᵖ (E × StdHilbert B)).injective
        ext <;> simp [inlOp, inrOp, hsnd]
      rw [heq]
      exact hC_sub (subset_closure ⟨bm, rfl⟩) (hinl_all _)
    have hinr_all : ∀ c : StdHilbert B, inrOp B E (StdHilbert B) c ∈ C := fun c => by
      have htend : Filter.Tendsto (fun n => inrOp B E (StdHilbert B) (StdHilbert.stdProj B n c))
          Filter.atTop (nhds (inrOp B E (StdHilbert B) c)) :=
        (inrOp B E (StdHilbert B)).toCLM.continuous.continuousAt.tendsto.comp
          (StdHilbert.tendsto_stdProj_apply c)
      refine isClosed_closure.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
      have hdecomp : StdHilbert.stdProj B n c = ∑ k ∈ Finset.range n, StdHilbert.stdSingle B k (MulOpposite.op (c.seq k)) := by
        apply StdHilbert.ext; intro m
        change (if m < n then c.seq m else 0) = _
        have hseq : ∀ s : Finset ℕ,
            (∑ k ∈ s, StdHilbert.stdSingle B k (MulOpposite.op (c.seq k))).seq m =
              ∑ k ∈ s, (StdHilbert.stdSingle B k (MulOpposite.op (c.seq k))).seq m := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hseq]
        by_cases hm : m < n
        · rw [ite_eq_left hm, Finset.sum_eq_single m]
          · simp [StdHilbert.stdSingle_apply_seq]
          · intro k _ hk; simp [StdHilbert.stdSingle_apply_seq, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_range.mpr hm) h
        · rw [ite_eq_right hm]
          refine (Finset.sum_eq_zero fun k hk => ?_).symm
          have hkm : m ≠ k := by have := Finset.mem_range.mp hk; omega
          simp [StdHilbert.stdSingle_apply_seq, hkm]
      rw [hdecomp]
      have hsum : ∀ s : Finset ℕ,
          inrOp B E (StdHilbert B) (∑ k ∈ s, StdHilbert.stdSingle B k (MulOpposite.op (c.seq k))) ∈ C := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp [(inrOp B E (StdHilbert B)).map_zero, hC_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, (inrOp B E (StdHilbert B)).map_add]
          exact hC_add (hinr_gen a (c.seq a)) ih
      exact hsum (Finset.range n)
    intro p
    have heq : p = inlOp B E (StdHilbert B) p.fst + inrOp B E (StdHilbert B) p.snd := by
      apply (WithCStarModule.equiv Bᵐᵒᵖ (E × StdHilbert B)).injective
      ext <;> simp [inlOp, inrOp]
    rw [heq]; exact hC_add (hinl_all p.fst) (hinr_all p.snd)
  -- Density of range T* in ℋ_B: T*(0, w₂(m)⁻¹ e_m b) = e_m b!
  have hTadj_dense : Dense (Set.range T.adj) := by
    let C := closure (Set.range T.adj)
    have hC_add : ∀ {p q}, p ∈ C → q ∈ C → p + q ∈ C := fun hp hq => by
      have hsub : (fun r : _ × _ => r.1 + r.2) '' (Set.range T.adj ×ˢ Set.range T.adj) ⊆ Set.range T.adj := by
        rintro _ ⟨⟨_, _⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩; exact ⟨a + b, T.adj.map_add a b⟩
      exact closure_minimal (hsub.trans subset_closure) isClosed_closure
        (image_closure_subset_closure_image continuous_add
          (⟨(_, _), by rw [closure_prod_eq]; exact ⟨hp, hq⟩, rfl⟩))
    have hC_zero : (0 : StdHilbert B) ∈ C := subset_closure ⟨0, T.adj.map_zero⟩
    have hgen : ∀ (m : ℕ) (b : B), StdHilbert.stdSingle B m (MulOpposite.op b) ∈ C := fun m b => by
      refine subset_closure ⟨inrOp B E (StdHilbert B)
        (StdHilbert.stdSingle B m (MulOpposite.op ((((w₂ m)⁻¹ : ℝ) : ℂ) • b))), ?_⟩
      apply StdHilbert.ext; intro k
      change ((w₁ k : ℝ) : ℂ) • innerR B (x k) 0 +
          ((w₂ k : ℝ) : ℂ) • (if k = m then (((w₂ m)⁻¹ : ℝ) : ℂ) • b else 0) = _
      simp only [innerR_zero_right, smul_zero, zero_add, StdHilbert.stdSingle_apply_seq, MulOpposite.unop_op]
      by_cases hk : k = m
      · subst hk
        simp only [ite_true, smul_smul]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hw₂_pos k).ne', Complex.ofReal_one, one_smul]
      · simp [hk]
    intro c
    refine isClosed_closure.mem_of_tendsto (StdHilbert.tendsto_stdProj_apply c)
      (Filter.Eventually.of_forall fun n => ?_)
    have hdecomp : StdHilbert.stdProj B n c = ∑ k ∈ Finset.range n, StdHilbert.stdSingle B k (MulOpposite.op (c.seq k)) := by
      apply StdHilbert.ext; intro m
      change (if m < n then c.seq m else 0) = _
      have hseq : ∀ s : Finset ℕ,
          (∑ k ∈ s, StdHilbert.stdSingle B k (MulOpposite.op (c.seq k))).seq m =
            ∑ k ∈ s, (StdHilbert.stdSingle B k (MulOpposite.op (c.seq k))).seq m := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hseq]
      by_cases hm : m < n
      · rw [ite_eq_left hm, Finset.sum_eq_single m]
        · simp [StdHilbert.stdSingle_apply_seq]
        · intro k _ hk; simp [StdHilbert.stdSingle_apply_seq, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_range.mpr hm) h
      · rw [ite_eq_right hm]
        refine (Finset.sum_eq_zero fun k hk => ?_).symm
        have hkm : m ≠ k := by have := Finset.mem_range.mp hk; omega
        simp [StdHilbert.stdSingle_apply_seq, hkm]
    rw [hdecomp]
    have hsum : ∀ s : Finset ℕ,
        (∑ k ∈ s, StdHilbert.stdSingle B k (MulOpposite.op (c.seq k))) ∈ C := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => exact hC_zero
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact hC_add (hgen a (c.seq a)) ih
    exact hsum (Finset.range n)
  exact (unitaryOfDenseRange T hT_dense hTadj_dense).symm

end KasparovStab

/-! ### `K₀(𝒦_B(ℋ_B)) ≃+ K₀(B)` -/

section K0CompactEquiv

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Non-unital `⋆`-homomorphism `Mat n B →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) B`. -/
private def matToCStarMatrixNU (B : Type*) [NonUnitalRing B] [StarRing B] [Module ℂ B] (n : ℕ) :
    Mat n B →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) B where
  toFun := CStarMatrix.ofMatrix
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

/-- Non-unital `⋆`-algebra equivalence `Mat n B ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) B`. -/
private def matCStarMatrixStarAlgEquiv (B : Type*) [NonUnitalRing B] [StarRing B] [Module ℂ B]
    (n : ℕ) : Mat n B ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) B :=
  { CStarMatrix.ofMatrix with
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    map_star' := fun _ => rfl }

/-- Embedding `Mat n B →⋆ₙₐ[ℂ] CompactOps B (StdHilbert B)` via `stdMatEmbed`. -/
private noncomputable def stdMatEmbedMat (B : Type*) [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (n : ℕ) :
    Mat n B →⋆ₙₐ[ℂ] CompactOps B (StdHilbert B) :=
  (stdMatEmbed B n).comp (matToCStarMatrixNU B n)

private lemma stdMatEmbedMat_injective (n : ℕ) : Function.Injective (stdMatEmbedMat B n) :=
  (stdMatEmbed_injective B n).comp CStarMatrix.ofMatrix.injective

private lemma stdMatEmbed_eval_seq (m : ℕ) (M : CStarMatrix (Fin m) (Fin m) B)
    (x : StdHilbert B) (k : ℕ) :
    ((stdMatEmbed B m M).1 x).seq k =
      if hk : k < m then ∑ j : Fin m, M ⟨k, hk⟩ j * x.seq j.val else 0 := by
  change (((StdHilbert.stdProjRangeEmbed B m).comp
    (cstarMatrixToAdjointable B m M)).comp
    (StdHilbert.stdProjRangeEmbed B m).adj x).seq k = _
  simp only [Adjointable.comp_apply, Adjointable.adj_apply, StdHilbert.stdProjRangeEmbed]
  split_ifs with hk
  · simp only [cstarMatrixToAdjointable, NonUnitalStarAlgHom.coe_mk', NonUnitalAlgHom.coe_mk,
      WithCStarModule.equiv_symm_pi_apply, MulOpposite.unop_op]
  · rfl

private lemma stdMatEmbedMat_comp_cornerHom (n : ℕ) (hn : 0 < n) :
    (stdMatEmbedMat B n).comp (cornerHom n hn) = stdCornerCompact B := by
  ext b : 1
  apply Subtype.ext
  apply Adjointable.ext; intro x
  apply StdHilbert.ext; intro k
  change ((stdMatEmbed B n (CStarMatrix.ofMatrix (cornerHom n hn b))).1 x).seq k =
    ((stdMatEmbed B 1 (CStarMatrix.ofMatrix (fun _ _ => b))).1 x).seq k
  rw [stdMatEmbed_eval_seq, stdMatEmbed_eval_seq]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [hn, Nat.one_pos, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨0, hn⟩, Finset.sum_eq_single ⟨0, Nat.one_pos⟩]
    · change (cornerHom n hn b) ⟨0, hn⟩ ⟨0, hn⟩ * x.seq 0 = b * x.seq 0
      simp [cornerHom_apply]
    · intro j _ hj; exact absurd (Subsingleton.elim j _) hj
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; change (cornerHom n hn b) ⟨0, hn⟩ j * x.seq j.val = 0; simp [cornerHom_apply, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnot1 : ¬k < 1 := by omega
    simp only [hnot1, ↓reduceDIte]
    split_ifs with hkn
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hne : (⟨k, hkn⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h => hk0 (congrArg Fin.val h)
      simp [cornerHom_apply, hne]
    · rfl

private lemma stdMatEmbed_pad {m n : ℕ} (h : m ≤ n) (M : CStarMatrix (Fin m) (Fin m) B) :
    ∃ M' : CStarMatrix (Fin n) (Fin n) B, stdMatEmbed B n M' = stdMatEmbed B m M := by
  let M' : CStarMatrix (Fin n) (Fin n) B :=
    CStarMatrix.ofMatrix fun r s =>
      if hr : r.val < m then
        if hs : s.val < m then M ⟨r.val, hr⟩ ⟨s.val, hs⟩ else 0
      else 0
  refine ⟨M', Subtype.ext (Adjointable.ext fun x => StdHilbert.ext fun k => ?_)⟩
  rw [stdMatEmbed_eval_seq, stdMatEmbed_eval_seq]
  have hM'_apply : ∀ (r s : Fin n), M' r s =
      if hr : r.val < m then (if hs : s.val < m then M ⟨r.val, hr⟩ ⟨s.val, hs⟩ else 0) else 0 :=
    fun _ _ => rfl
  by_cases hk1 : k < m
  · have hk2 : k < n := lt_of_lt_of_le hk1 h
    simp only [hk2, hk1, ↓reduceDIte]
    have hsub : ∑ j : Fin n, M' ⟨k, hk2⟩ j * x.seq j.val =
        ∑ j ∈ Finset.univ.filter (fun s : Fin n => s.val < m), M' ⟨k, hk2⟩ j * x.seq j.val :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
        have hnj : ¬j.val < m := by simpa using hj
        rw [hM'_apply]; simp [hk1, hnj]).symm
    rw [hsub]
    refine Finset.sum_bij (fun (s : Fin n) hs => (⟨s.val, (Finset.mem_filter.mp hs).2⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun t _ => ⟨⟨t.val, lt_of_lt_of_le t.isLt h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, rfl⟩)
      (fun s hs => by
        have hslt : s.val < m := (Finset.mem_filter.mp hs).2
        rw [hM'_apply]; simp [hk1, hslt])
  · by_cases hk2 : k < n
    · simp only [hk2, hk1, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ => by rw [hM'_apply]; simp [hk1]
    · simp only [hk2, hk1, ↓reduceDIte]

/-- Entrywise norm bound for `CStarMatrix`: `‖M i j‖ ≤ ‖M‖`. -/
private lemma cstarMatrix_norm_entry_le {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {d : ℕ}
    (M : CStarMatrix (Fin d) (Fin d) C) (i j : Fin d) :
    ‖M i j‖ ≤ ‖M‖ := by
  by_cases h0 : ‖M i j‖ = 0
  · rw [h0]; exact norm_nonneg M
  have hpos : 0 < ‖M i j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  let S := cstarMatrixToAdjointable C d M
  have hSnorm : ‖S‖ = ‖M‖ :=
    NonUnitalStarAlgHom.norm_map (cstarMatrixToAdjointable C d)
      (cstarMatrixToAdjointable_injective (B := C) d) M
  let v : StdFinite d C := stdFinBasis C d j (star (M i j))
  have hv_norm : ‖v‖ = ‖M i j‖ := by
    rw [norm_eq_sqrt_norm_innerR_self (B := C) v]
    have hinner : innerR C v v = M i j * star (M i j) := by
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star]
      rw [Finset.sum_eq_single j]
      · simp [v, stdFinBasis_apply, star_star]
      · intro k _ hk; simp [v, stdFinBasis_apply, hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hinner, show M i j * star (M i j) = star (star (M i j)) * star (M i j) by rw [star_star],
      CStarRing.norm_star_mul_self, norm_star, Real.sqrt_mul_self (norm_nonneg _)]
  have hcoord_eq : ((S v) i).unop = M i j * star (M i j) := by
    change ∑ k : Fin d, M i k * (v k).unop = M i j * star (M i j)
    rw [Finset.sum_eq_single j]
    · simp [v, stdFinBasis_apply]
    · intro k _ hk; simp [v, stdFinBasis_apply, hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcoord_le : ‖((S v) i).unop‖ ≤ ‖S v‖ := by
    rw [norm_eq_sqrt_norm_innerR_self (B := C) (S v)]
    have hpos_i : 0 ≤ star ((S v) i).unop * ((S v) i).unop := star_mul_self_nonneg _
    have hle_sum : star ((S v) i).unop * ((S v) i).unop ≤ innerR C (S v) (S v) := by
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star]
      exact Finset.single_le_sum (f := fun k => star ((S v) k).unop * ((S v) k).unop)
        (fun k _ => star_mul_self_nonneg _) (Finset.mem_univ i)
    have hnle := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_sum hpos_i
    rw [CStarRing.norm_star_mul_self] at hnle
    calc ‖((S v) i).unop‖
        = √(‖((S v) i).unop‖ * ‖((S v) i).unop‖) := (Real.sqrt_mul_self (norm_nonneg _)).symm
      _ ≤ √‖innerR C (S v) (S v)‖ := Real.sqrt_le_sqrt hnle
  have hsq : ‖M i j‖ * ‖M i j‖ ≤ ‖M‖ * ‖M i j‖ := by
    calc ‖M i j‖ * ‖M i j‖
        = ‖star (star (M i j)) * star (M i j)‖ := by rw [CStarRing.norm_star_mul_self, norm_star]
      _ = ‖((S v) i).unop‖ := by rw [hcoord_eq, star_star]
      _ ≤ ‖S v‖ := hcoord_le
      _ ≤ ‖S‖ * ‖v‖ := Adjointable.opNorm_apply_le S v
      _ = ‖M‖ * ‖M i j‖ := by rw [hSnorm, hv_norm]
  exact le_of_mul_le_mul_right hsq hpos

/-- Entrywise sum norm bound for `CStarMatrix`: `‖M‖ ≤ ∑ i, ∑ j, ‖M i j‖`. -/
private lemma cstarMatrix_norm_le_sum {C : Type*} [NonUnitalCStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {d : ℕ}
    (M : CStarMatrix (Fin d) (Fin d) C) :
    ‖M‖ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ := by
  let S := cstarMatrixToAdjointable C d M
  have hSnorm : ‖S‖ = ‖M‖ :=
    NonUnitalStarAlgHom.norm_map (cstarMatrixToAdjointable C d)
      (cstarMatrixToAdjointable_injective (B := C) d) M
  rw [← hSnorm]
  refine ContinuousLinearMap.opNorm_le_bound S.toCLM (by positivity) fun x => ?_
  have hcoord_le : ∀ j : Fin d, ‖(x j).unop‖ ≤ ‖x‖ := fun j => by
    rw [norm_eq_sqrt_norm_innerR_self (B := C) x]
    have hpos_j : 0 ≤ star (x j).unop * (x j).unop := star_mul_self_nonneg _
    have hle_sum : star (x j).unop * (x j).unop ≤ innerR C x x := by
      simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
        Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star]
      exact Finset.single_le_sum (f := fun k => star (x k).unop * (x k).unop)
        (fun k _ => star_mul_self_nonneg _) (Finset.mem_univ j)
    have hnle := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_sum hpos_j
    rw [CStarRing.norm_star_mul_self] at hnle
    calc ‖(x j).unop‖
        = √(‖(x j).unop‖ * ‖(x j).unop‖) := (Real.sqrt_mul_self (norm_nonneg _)).symm
      _ ≤ √‖innerR C x x‖ := Real.sqrt_le_sqrt hnle
  have hrow : ∀ i : Fin d, ‖((S x) i).unop‖ ≤ (∑ j : Fin d, ‖M i j‖) * ‖x‖ := fun i => by
    change ‖∑ j : Fin d, M i j * (x j).unop‖ ≤ _
    calc ‖∑ j : Fin d, M i j * (x j).unop‖
        ≤ ∑ j : Fin d, ‖M i j * (x j).unop‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖M i j‖ * ‖(x j).unop‖ := Finset.sum_le_sum fun j _ => norm_mul_le _ _
      _ ≤ ∑ j : Fin d, ‖M i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hcoord_le j) (norm_nonneg _)
      _ = (∑ j : Fin d, ‖M i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hsqrt_sum : √(∑ i : Fin d, ‖((S x) i).unop‖ ^ 2) ≤ ∑ i : Fin d, ‖((S x) i).unop‖ := by
    have hsq : ∑ i : Fin d, ‖((S x) i).unop‖ ^ 2 ≤ (∑ i : Fin d, ‖((S x) i).unop‖) ^ 2 := by
      have : ∀ s : Finset (Fin d), ∑ i ∈ s, ‖((S x) i).unop‖ ^ 2 ≤ (∑ i ∈ s, ‖((S x) i).unop‖) ^ 2 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          nlinarith [norm_nonneg (((S x) a).unop), Finset.sum_nonneg fun i (_ : i ∈ s) => norm_nonneg (((S x) i).unop)]
      exact this Finset.univ
    calc √(∑ i : Fin d, ‖((S x) i).unop‖ ^ 2)
        ≤ √((∑ i : Fin d, ‖((S x) i).unop‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ∑ i : Fin d, ‖((S x) i).unop‖ := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  calc ‖S.toCLM x‖
      = √‖innerR C (S x) (S x)‖ := norm_eq_sqrt_norm_innerR_self (B := C) (S x)
    _ ≤ √(∑ i : Fin d, ‖((S x) i).unop‖ ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          simp only [innerR, WithCStarModule.pi_inner, WithCStarModule.inner_def,
            Finset.unop_sum, MulOpposite.unop_mul, MulOpposite.unop_star]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [CStarRing.norm_star_mul_self, sq])
    _ ≤ ∑ i : Fin d, ‖((S x) i).unop‖ := hsqrt_sum
    _ ≤ ∑ i : Fin d, (∑ j : Fin d, ‖M i j‖) * ‖x‖ := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Diagonal block matrix used to split `cornerHom n hn` in `K0Unital`. -/
private def cornerHomBlock {B : Type*} [NonUnitalCStarAlgebra B] (n d : ℕ) (hn : 0 < n)
    (Q : Mat d (Unitization ℂ B)) (m : ℕ) : Mat (n * d) (Unitization ℂ B) :=
  Matrix.of fun a b =>
    let ra := (finProdFinEquiv.symm a).1
    let ia := (finProdFinEquiv.symm a).2
    let rb := (finProdFinEquiv.symm b).1
    let ib := (finProdFinEquiv.symm b).2
    if ra = rb ∧ ra.val < m then
      (if ra = ⟨0, hn⟩ then Q ia ib else unitizationScalarHom B (Q ia ib))
    else 0

private lemma cornerHomBlock_apply {B : Type*} [NonUnitalCStarAlgebra B] (n d : ℕ) (hn : 0 < n)
    (Q : Mat d (Unitization ℂ B)) (m : ℕ) (r s : Fin n) (i j : Fin d) :
    cornerHomBlock n d hn Q m (finProdFinEquiv (r, i)) (finProdFinEquiv (s, j)) =
      if r = s ∧ r.val < m then
        (if r = ⟨0, hn⟩ then Q i j else unitizationScalarHom B (Q i j))
      else 0 := by
  dsimp only [cornerHomBlock, Matrix.of_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma cornerHomBlock_isStarProjection {B : Type*} [NonUnitalCStarAlgebra B]
    (n d : ℕ) (hn : 0 < n) (Q : Mat d (Unitization ℂ B)) (hQ : IsStarProjection Q) (m : ℕ) :
    IsStarProjection (cornerHomBlock n d hn Q m) := by
  let sB := unitizationScalarHom B
  constructor
  · refine Matrix.ext fun a b => ?_
    obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective b
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [cornerHomBlock_apply]
    by_cases hr : r.val < m
    · rw [Finset.sum_eq_single r]
      · by_cases hrs : r = s
        · subst hrs
          simp only [hr, and_self, ↓reduceIte]
          by_cases hr0 : r = ⟨0, hn⟩
          · subst hr0; simpa [Matrix.mul_apply] using congrFun (congrFun hQ.isIdempotentElem.eq i) j
          · simp only [hr0, ↓reduceIte]
            have hidem := congrFun (congrFun (IsStarProjection.map hQ (mapMat d sB)).isIdempotentElem.eq i) j
            simpa [Matrix.mul_apply, mapMat_apply, sB] using hidem
        · simp [hrs]
      · intro t _ ht; simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ r) h
    · simp only [hr, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun k _ => by simp
  · refine Matrix.ext fun a b => ?_
    obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective b
    change star (cornerHomBlock n d hn Q m (finProdFinEquiv (s, j)) (finProdFinEquiv (r, i))) =
      cornerHomBlock n d hn Q m (finProdFinEquiv (r, i)) (finProdFinEquiv (s, j))
    simp only [cornerHomBlock_apply]
    by_cases hrs : r = s
    · subst hrs
      by_cases hr : r.val < m
      · simp only [hr, and_self, ↓reduceIte]
        by_cases hr0 : r = ⟨0, hn⟩
        · subst hr0; simpa using congrFun (congrFun hQ.isSelfAdjoint.star_eq i) j
        · simp only [hr0, ↓reduceIte]
          have hsa := congrFun (congrFun (IsStarProjection.map hQ (mapMat d sB)).isSelfAdjoint.star_eq i) j
          simpa [Matrix.conjTranspose_apply, mapMat_apply, sB] using hsa
      · simp [hr]
    · simp [hrs, Ne.symm hrs]

private lemma cornerHomBlock_class {B : Type*} [NonUnitalCStarAlgebra B]
    (n d : ℕ) (hn : 0 < n) (Q : Mat d (Unitization ℂ B)) (hQ : IsStarProjection Q)
    (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    K0Unital.classOf (cornerHomBlock n d hn Q m) (cornerHomBlock_isStarProjection n d hn Q hQ m) =
      K0Unital.classOf Q hQ +
        (m - 1) • K0Unital.classOf (mapMat d (unitizationScalarHom B) Q)
          (IsStarProjection.map hQ _) := by
  let sB := unitizationScalarHom B
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.sub_self, zero_smul, add_zero]
      let v : Matrix (Fin d) (Fin (n * d)) (Unitization ℂ B) :=
        fun i b => if (finProdFinEquiv.symm b).1 = ⟨0, hn⟩ then Q i (finProdFinEquiv.symm b).2 else 0
      refine congrArg K0Unital.of (Quotient.sound ⟨v, ?_, ?_⟩)
      · refine Matrix.ext fun a b => ?_
        obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective a
        obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective b
        change ∑ k : Fin d, star (v k (finProdFinEquiv (r, i))) * v k (finProdFinEquiv (s, j)) =
          cornerHomBlock n d hn Q 1 (finProdFinEquiv (r, i)) (finProdFinEquiv (s, j))
        rw [cornerHomBlock_apply]
        dsimp only [v]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        by_cases hr0 : r = ⟨0, hn⟩ <;> by_cases hs0 : s = ⟨0, hn⟩
        · subst hr0; subst hs0
          simp only [↓reduceIte, and_self, show (0 : ℕ) < 1 by omega]
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
            congrFun (congrFun (proj_conjTranspose_mul hQ) i) j
        · subst hr0; simp [hs0, Ne.symm hs0]
        · subst hs0; simp [hr0]
        · have hnr : ¬r.val < 1 := by intro h; exact hr0 (Fin.ext (by dsimp; omega))
          simp [hr0, hs0, hnr]
      · refine Matrix.ext fun i j => ?_
        change ∑ b : Fin (n * d), v i b * star (v j b) = Q i j
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, hn⟩]
        · simp only [v, Equiv.symm_apply_apply, ↓reduceIte]
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
            congrFun (congrFun (proj_mul_conjTranspose hQ) i) j
        · intro r _ hr
          exact Finset.sum_eq_zero fun k _ => by dsimp only [v]; rw [Equiv.symm_apply_apply]; simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
    · have hmpos : 1 ≤ m := by omega
      have hblock_step :
          K0Unital.classOf (cornerHomBlock n d hn Q (m + 1))
            (cornerHomBlock_isStarProjection n d hn Q hQ (m + 1)) =
          K0Unital.classOf (cornerHomBlock n d hn Q m)
            (cornerHomBlock_isStarProjection n d hn Q hQ m) +
            K0Unital.classOf (mapMat d sB Q) (IsStarProjection.map hQ _) := by
        let bm := cornerHomBlock n d hn Q m
        have hbm := cornerHomBlock_isStarProjection n d hn Q hQ m
        let Pstep : Mat (n * d + d) (Unitization ℂ B) := diagSum bm (mapMat d sB Q)
        have hPstep : IsStarProjection Pstep :=
          isStarProjection_diagSum hbm (IsStarProjection.map hQ _)
        let v : Matrix (Fin (n * d + d)) (Fin (n * d)) (Unitization ℂ B) :=
          fun c a =>
            let ra := (finProdFinEquiv.symm a).1
            let ia := (finProdFinEquiv.symm a).2
            match finSumFinEquiv.symm c with
            | Sum.inl c' => bm c' a
            | Sum.inr j => if ra.val = m then sB (Q j ia) else 0
        have hmv : ProjZeroEq ⟨n * d, cornerHomBlock n d hn Q (m + 1),
            cornerHomBlock_isStarProjection n d hn Q hQ (m + 1)⟩ ⟨n * d + d, Pstep, hPstep⟩ := by
          refine ⟨v, ?_, ?_⟩
          · refine Matrix.ext fun a b => ?_
            obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective a
            obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective b
            change ∑ c : Fin (n * d + d), star (v c (finProdFinEquiv (r, i))) *
                v c (finProdFinEquiv (s, j)) =
              cornerHomBlock n d hn Q (m + 1) (finProdFinEquiv (r, i)) (finProdFinEquiv (s, j))
            rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
            simp only [v, Equiv.symm_apply_apply]
            have hpart1 : ∑ c' : Fin (n * d), star (bm c' (finProdFinEquiv (r, i))) *
                bm c' (finProdFinEquiv (s, j)) =
                bm (finProdFinEquiv (r, i)) (finProdFinEquiv (s, j)) := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
                congrFun (congrFun (proj_conjTranspose_mul hbm)
                  (finProdFinEquiv (r, i))) (finProdFinEquiv (s, j))
            rw [hpart1]
            by_cases hrm : r.val = m <;> by_cases hsm : s.val = m
            · have hrs : r = s := Fin.ext (by omega)
              subst hrs
              have hbm0 : bm (finProdFinEquiv (r, i)) (finProdFinEquiv (r, j)) = 0 := by
                change cornerHomBlock n d hn Q m (finProdFinEquiv (r, i)) (finProdFinEquiv (r, j)) = 0
                rw [cornerHomBlock_apply]; simp [hrm]
              rw [hbm0, zero_add, cornerHomBlock_apply]
              have hne0 : r ≠ ⟨0, hn⟩ := fun h => hm0 (by rw [← hrm, h])
              rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_right hne0]
              have hmul := congrFun (congrFun (proj_conjTranspose_mul (IsStarProjection.map hQ (mapMat d sB))) i) j
              simpa [hrm, Matrix.mul_apply, Matrix.conjTranspose_apply, mapMat_apply, sB] using hmul
            · have hne : r ≠ s := fun h => hsm (h ▸ hrm)
              simp only [hrm, hsm, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, bm,
                cornerHomBlock_apply, hne, false_and]
            · have hne : r ≠ s := fun h => hrm (h ▸ hsm)
              simp only [hrm, hsm, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
                bm, cornerHomBlock_apply, hne, false_and]
            · simp only [hrm, hsm, ↓reduceIte, star_zero, zero_mul, Finset.sum_const_zero, add_zero,
                bm, cornerHomBlock_apply]
              have hiff : r.val < m ↔ r.val < m + 1 := by omega
              simp [hiff]
          · refine Matrix.ext fun c₁ c₂ => ?_
            change ∑ a : Fin (n * d), v c₁ a * star (v c₂ a) = Pstep c₁ c₂
            rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            cases h1 : finSumFinEquiv.symm c₁ with
            | inl c₁' =>
              cases h2 : finSumFinEquiv.symm c₂ with
              | inl c₂' =>
                have hrhs : Pstep c₁ c₂ = bm c₁' c₂' := by
                  simp [Pstep, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
                rw [hrhs]
                have hsum := congrFun (congrFun (proj_mul_conjTranspose hbm) c₁') c₂'
                rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hsum
                simpa [v, h1, h2, Matrix.conjTranspose_apply] using hsum
              | inr j₂ =>
                have hrhs : Pstep c₁ c₂ = 0 := by
                  simp [Pstep, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
                rw [hrhs]
                refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ => ?_
                dsimp only [v]
                rw [h1, h2, Equiv.symm_apply_apply]
                by_cases hrm : r.val = m
                · have hbm0 : bm c₁' (finProdFinEquiv (r, i)) = 0 := by
                    obtain ⟨⟨r₁, i₁⟩, hc₁⟩ := finProdFinEquiv.surjective c₁'
                    change cornerHomBlock n d hn Q m c₁' (finProdFinEquiv (r, i)) = 0
                    rw [← hc₁, cornerHomBlock_apply]
                    by_cases he : r₁ = r
                    · subst he; simp [hrm]
                    · simp [he]
                  simp [hrm, hbm0]
                · simp [hrm]
            | inr j₁ =>
              cases h2 : finSumFinEquiv.symm c₂ with
              | inl c₂' =>
                have hrhs : Pstep c₁ c₂ = 0 := by
                  simp [Pstep, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
                rw [hrhs]
                refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ => ?_
                dsimp only [v]
                rw [h1, h2, Equiv.symm_apply_apply]
                by_cases hrm : r.val = m
                · have hbm0 : bm c₂' (finProdFinEquiv (r, i)) = 0 := by
                    obtain ⟨⟨r₂, i₂⟩, hc₂⟩ := finProdFinEquiv.surjective c₂'
                    change cornerHomBlock n d hn Q m c₂' (finProdFinEquiv (r, i)) = 0
                    rw [← hc₂, cornerHomBlock_apply]
                    by_cases he : r₂ = r
                    · subst he; simp [hrm]
                    · simp [he]
                  simp [hrm, hbm0]
                · simp [hrm]
              | inr j₂ =>
                have hrhs : Pstep c₁ c₂ = sB (Q j₁ j₂) := by
                  simp [Pstep, diagSum, rectDiagSum, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2, mapMat_apply]
                rw [hrhs]
                have hmlt : m < n := by omega
                rw [Finset.sum_eq_single ⟨m, hmlt⟩]
                · have hcongr : ∑ i : Fin d, v c₁ (finProdFinEquiv (⟨m, hmlt⟩, i)) *
                      star (v c₂ (finProdFinEquiv (⟨m, hmlt⟩, i))) =
                      ∑ i : Fin d, sB (Q j₁ i) * star (sB (Q j₂ i)) :=
                    Finset.sum_congr rfl fun i _ => by
                      dsimp only [v]
                      rw [h1, h2, Equiv.symm_apply_apply]
                      simp
                  rw [hcongr]
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mapMat_apply] using
                    congrFun (congrFun (proj_mul_conjTranspose (IsStarProjection.map hQ (mapMat d sB))) j₁) j₂
                · intro r _ hr
                  have hne : r.val ≠ m := fun h => hr (Fin.ext h)
                  exact Finset.sum_eq_zero fun i _ => by
                    dsimp only [v]; rw [h1, h2, Equiv.symm_apply_apply]; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
        rw [← K0Unital.classOf_diagSum bm hbm (mapMat d sB Q) (IsStarProjection.map hQ _)]
        exact congrArg K0Unital.of (Quotient.sound hmv)
      rw [hblock_step, ih hmpos (by omega)]
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, add_nsmul, one_nsmul, add_assoc]

private lemma norm_unitizationProjHom_le {C : Type*} [NonUnitalCStarAlgebra C]
    (z : Unitization ℂ C) : ‖unitizationProjHom C z‖ ≤ ‖z‖ := by
  have : NormOneClass (Unitization ℂ C) := ⟨by simp⟩
  have hmem : unitizationProjHom C z ∈ spectrum ℂ z := by
    rw [spectrum.mem_iff]
    intro hu
    have hmap : IsUnit (unitizationProjHom C (algebraMap ℂ (Unitization ℂ C) (unitizationProjHom C z) - z)) :=
      hu.map (unitizationProjHom C)
    rw [map_sub, Unitization.algebraMap_eq_inl,
      show unitizationProjHom C (Unitization.inl (unitizationProjHom C z)) = unitizationProjHom C z from rfl,
      sub_self] at hmap
    exact not_isUnit_zero hmap
  exact spectrum.norm_le_norm_of_mem hmem

private lemma isStarProjection_norm_le_one {A : Type*} [CStarAlgebra A] {r : A}
    (hr : IsStarProjection r) : ‖r‖ ≤ 1 := by
  rcases eq_or_lt_of_le (norm_nonneg r) with h0 | hpos
  · linarith
  · have hsq : ‖r‖ * ‖r‖ = ‖r‖ := by
      rw [← CStarRing.norm_star_mul_self, hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq]
    exact le_of_mul_le_mul_right (by linarith : ‖r‖ * ‖r‖ ≤ 1 * ‖r‖) hpos

private lemma k0ClassOf_congr {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {d : ℕ} {P Q : Mat d A} {hP : IsStarProjection P} {hQ : IsStarProjection Q} (h : P = Q) :
    K0Unital.classOf P hP = K0Unital.classOf Q hQ := by
  cases h; rfl

private lemma spectrum_real_isStarProjection {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {s0 : A} (hs0 : IsStarProjection s0) :
    ∀ t ∈ spectrum ℝ s0, t = 0 ∨ t = 1 := fun t ht => by
  have hcont_q : ContinuousOn (fun s : ℝ => s * s - s) (spectrum ℝ s0) :=
    (continuousOn_id.mul continuousOn_id).sub continuousOn_id
  have hm := cfc_map_spectrum (fun s : ℝ => s * s - s) s0 (hf := hcont_q) (ha := hs0.isSelfAdjoint)
  have h0 : cfc (fun s : ℝ => s * s - s) s0 = 0 := by
    have hsq_eq : cfc (fun s : ℝ => s * s) s0 = s0 * s0 := by
      have hm := cfc_mul (fun s : ℝ => s) (fun s : ℝ => s) s0
        continuousOn_id continuousOn_id
      rw [show (fun s : ℝ => s) = id from rfl, cfc_id ℝ s0 hs0.isSelfAdjoint] at hm
      exact hm
    rw [show (fun s : ℝ => s * s - s) = (fun s : ℝ => (s * s) - id s) from rfl,
      cfc_sub (fun s : ℝ => s * s) (id : ℝ → ℝ) s0
        (continuousOn_id.mul continuousOn_id) continuousOn_id,
      hsq_eq, cfc_id ℝ s0 hs0.isSelfAdjoint, hs0.isIdempotentElem.eq, sub_self]
  rw [h0] at hm
  have hzero : t * t - t ∈ spectrum ℝ (0 : A) := hm ▸ ⟨t, ht, rfl⟩
  have hval : t * t - t = 0 := by
    by_cases hnt : Nontrivial A
    · simpa using hzero
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact False.elim ((spectrum.mem_iff.mp ht) (isUnit_of_subsingleton _))
  rcases mul_eq_zero.mp (show t * (t - 1) = 0 by linarith) with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub_eq_zero.mp h)

omit [PartialOrder B] [StarOrderedRing B] in
private lemma cornerHom_stability_decomp (n d : ℕ) (hn : 0 < n)
    (Q : Mat d (Unitization ℂ B)) (hQ : IsStarProjection Q) :
    K0Unital.stabilityEquiv n hn
      (K0Unital.map ((unitizationMatInclRaw (C := B) n).comp (Unitization.starMap (cornerHom n hn)))
        (K0Unital.classOf Q hQ)) =
      K0Unital.classOf Q hQ +
        (n - 1) • K0Unital.classOf (mapMat d (unitizationScalarHom B) Q)
          (IsStarProjection.map hQ _) := by
    let ι : Unitization ℂ (Mat n B) →⋆ₐ[ℂ] Mat n (Unitization ℂ B) := unitizationMatInclRaw n
    let sB : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ B := unitizationScalarHom B
    let eB : K0Unital (Mat n (Unitization ℂ B)) ≃+ K0Unital (Unitization ℂ B) :=
      K0Unital.stabilityEquiv n hn
    let f : Unitization ℂ B →⋆ₐ[ℂ] Mat n (Unitization ℂ B) :=
      ι.comp (Unitization.starMap (cornerHom n hn))
    rw [K0Unital.map_classOf]
    have hst : eB (K0Unital.classOf (mapMat d f Q) (IsStarProjection.map hQ _)) =
        K0Unital.classOf (matMulEquiv d n (mapMat d f Q))
          (IsStarProjection.map (IsStarProjection.map hQ _) (matMulEquiv d n)) :=
      K0Unital.lift_of (K0Unital.of.comp (vMonoidStabilityEquiv (A := Unitization ℂ B) n hn).toAddMonoidHom) _
    rw [hst]
    have hf_apply : ∀ (z : Unitization ℂ B) (r s : Fin n),
        f z r s = if r = s then (if r = ⟨0, hn⟩ then z else sB z) else 0 := fun z r s => by
      change unitizationMatInclRaw n (Unitization.starMap (cornerHom n hn) z) r s = _
      rw [unitizationMatInclRaw_apply]
      have hfst : (Unitization.starMap (cornerHom n hn) z).fst = z.fst := by
        cases z using Unitization.ind with | inl_add_inr c b => simp [map_add, Unitization.algebraMap_eq_inl]
      have hsnd : (Unitization.starMap (cornerHom n hn) z).snd = cornerHom n hn z.snd := by
        cases z using Unitization.ind with | inl_add_inr c b =>
          simp [map_add, Unitization.algebraMap_eq_inl, Unitization.snd_inl]
      rw [hfst, hsnd, cornerHom_apply]
      by_cases hrs : r = s
      · subst hrs
        by_cases hr0 : r = ⟨0, hn⟩
        · subst hr0; simp [Unitization.inl_fst_add_inr_snd_eq]
        · simp [hr0, sB]
      · simp only [hrs, ↓reduceIte, zero_add]
        by_cases hr0 : r = ⟨0, hn⟩
        · have hs0 : s ≠ ⟨0, hn⟩ := fun h => hrs (hr0.trans h.symm)
          simp [hr0, hs0]
        · simp [hr0]
    let eIdx : Fin (d * n) ≃ Fin (n * d) :=
      finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin d) (Fin n)).trans finProdFinEquiv)
    let M : Mat (n * d) (Unitization ℂ B) :=
      reindexStarAlgEquiv eIdx (matMulEquiv d n (mapMat d f Q))
    have hM : IsStarProjection M :=
      isStarProjection_reindex eIdx (IsStarProjection.map (IsStarProjection.map hQ _) (matMulEquiv d n))
    have hcl_M : K0Unital.classOf (matMulEquiv d n (mapMat d f Q))
        (IsStarProjection.map (IsStarProjection.map hQ _) (matMulEquiv d n)) =
        K0Unital.classOf M hM :=
      congrArg K0Unital.of (Quotient.sound (projZeroEq_reindex eIdx _))
    rw [hcl_M]
    have hM_entry : ∀ (r s : Fin n) (i j : Fin d),
        M (finProdFinEquiv (r, i)) (finProdFinEquiv (s, j)) =
          if r = s then (if r = ⟨0, hn⟩ then Q i j else sB (Q i j)) else 0 := fun r s i j => by
      change matMulEquiv d n (mapMat d f Q) (eIdx.symm (finProdFinEquiv (r, i)))
        (eIdx.symm (finProdFinEquiv (s, j))) = _
      have he1 : eIdx.symm (finProdFinEquiv (r, i)) = finProdFinEquiv (i, r) := by simp [eIdx]
      have he2 : eIdx.symm (finProdFinEquiv (s, j)) = finProdFinEquiv (j, s) := by simp [eIdx]
      rw [he1, he2, matMulEquiv_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        mapMat_apply, hf_apply]
    have hM_eq : M = cornerHomBlock n d hn Q n := by
      refine Matrix.ext fun a b => ?_
      obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective a
      obtain ⟨⟨s, j⟩, rfl⟩ := finProdFinEquiv.surjective b
      rw [hM_entry, cornerHomBlock_apply]
      simp only [r.isLt, and_true]; rfl
    exact (k0ClassOf_congr hM_eq).trans (cornerHomBlock_class n d hn Q hQ n hn le_rfl)

private lemma k0ClassOfSubScalar_val {A : Type*} [NonUnitalCStarAlgebra A]
    {d : ℕ} (p : Mat d (Unitization ℂ A)) (hp : IsStarProjection p) :
    (K0.classOfSubScalar p hp).1 =
      K0Unital.classOf p hp -
        K0Unital.classOf (mapMat d (unitizationScalarHom A) p) (IsStarProjection.map hp _) := rfl

omit [PartialOrder B] [StarOrderedRing B] in
private lemma k0StabMap_apply_val (n : ℕ) (hn : 0 < n) (y : K0 (Mat n B)) :
    (k0StabMap n hn y).1 =
      K0Unital.stabilityEquiv n hn (K0Unital.map (unitizationMatInclRaw n) y.1) := rfl

omit [PartialOrder B] [StarOrderedRing B] in
/-- Left inverse relation: `k0StabMap n hn ∘ K0.map (cornerHom n hn) = id`. -/
lemma k0StabMap_comp_cornerHom (n : ℕ) (hn : 0 < n) (x : K0 B) :
    k0StabMap n hn (K0.map (cornerHom n hn) x) = x := by
  let ι : Unitization ℂ (Mat n B) →⋆ₐ[ℂ] Mat n (Unitization ℂ B) := unitizationMatInclRaw n
  let sB : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ B := unitizationScalarHom B
  let cHom : Unitization ℂ B →⋆ₐ[ℂ] Unitization ℂ (Mat n B) := Unitization.starMap (cornerHom n hn)
  let f : Unitization ℂ B →⋆ₐ[ℂ] Mat n (Unitization ℂ B) := ι.comp cHom
  obtain ⟨d, P, hP, hx⟩ := K0.exists_eq_classOfSubScalar x
  have hPc : IsStarProjection (mapMat d cHom P) := IsStarProjection.map hP (mapMat d cHom)
  have hPs : IsStarProjection (mapMat d sB P) := IsStarProjection.map hP (mapMat d sB)
  have hPsc : IsStarProjection (mapMat d cHom (mapMat d sB P)) := IsStarProjection.map hPs (mapMat d cHom)
  have hPcs : IsStarProjection (mapMat d (unitizationScalarHom (Mat n B)) (mapMat d cHom P)) :=
    IsStarProjection.map hPc (mapMat d (unitizationScalarHom (Mat n B)))
  have hmap_sc : mapMat d (unitizationScalarHom (Mat n B)) (mapMat d cHom P) =
      mapMat d cHom (mapMat d sB P) :=
    Matrix.ext fun i j =>
      congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap B (cornerHom n hn))) (P i j)
  have hstep1 : (K0.map (cornerHom n hn) x).1 =
      K0Unital.classOf (mapMat d cHom P) hPc - K0Unital.classOf (mapMat d cHom (mapMat d sB P)) hPsc := by
    rw [hx, K0.map_classOfSubScalar]
    have hraw : (K0.classOfSubScalar (mapMat d cHom P) hPc).1 =
        K0Unital.classOf (mapMat d cHom P) hPc -
          K0Unital.classOf (mapMat d (unitizationScalarHom (Mat n B)) (mapMat d cHom P)) hPcs := rfl
    exact hraw.trans (congrArg (K0Unital.classOf (mapMat d cHom P) hPc - ·) (k0ClassOf_congr hmap_sc))
  have h1 : ∀ (Q : Mat d (Unitization ℂ B)) (hQ : IsStarProjection Q),
      K0Unital.map ι (K0Unital.classOf (mapMat d cHom Q) (IsStarProjection.map hQ (mapMat d cHom))) =
        K0Unital.map f (K0Unital.classOf Q hQ) := fun Q hQ => by
    rw [K0Unital.map_classOf, K0Unital.map_classOf]
    exact k0ClassOf_congr (Matrix.ext fun _ _ => rfl)
  apply Subtype.ext
  rw [k0StabMap_apply_val, hstep1, map_sub, map_sub, h1 P hP, h1 (mapMat d sB P) hPs,
    cornerHom_stability_decomp n d hn P hP,
    cornerHom_stability_decomp n d hn (mapMat d sB P) hPs]
  have hidem : mapMat d sB (mapMat d sB P) = mapMat d sB P :=
    Matrix.ext fun i j => by simp [sB, mapMat_apply]
  rw [k0ClassOf_congr (hQ := hPs) hidem, add_sub_add_right_eq_sub, hx]
  rfl

lemma K0_map_cornerHom_bijective (n : ℕ) (hn : 0 < n) :
    Function.Bijective (K0.map (cornerHom (A := B) n hn)) := by
  constructor
  · intro x y h
    rw [← k0StabMap_comp_cornerHom n hn x, ← k0StabMap_comp_cornerHom n hn y]
    exact congrArg (k0StabMap n hn) h
  · intro y
    refine ⟨K0.stabilityEquiv (C := B) n hn y, ?_⟩
    apply (K0.stabilityEquiv (C := B) n hn).injective
    exact k0StabMap_comp_cornerHom n hn (K0.stabilityEquiv (C := B) n hn y)

/-- Spectrum perturbation bound: for self-adjoint `x` in a unital C*-algebra and `t ∈ spectrum ℝ x`,
`|t - 1| ≤ ‖x - 1‖`. -/
private lemma normOneClass_of_cstar_nontrivial {A : Type*} [CStarAlgebra A] [Nontrivial A] :
    NormOneClass A := ⟨by
  rcases eq_or_lt_of_le (norm_nonneg (1 : A)) with h0 | hpos
  · exact absurd (norm_eq_zero.mp h0.symm) one_ne_zero
  · have hsq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
      rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
    exact le_antisymm
      (le_of_mul_le_mul_right (by linarith : ‖(1 : A)‖ * ‖(1 : A)‖ ≤ 1 * ‖(1 : A)‖) hpos)
      (le_of_mul_le_mul_right (by linarith : 1 * ‖(1 : A)‖ ≤ ‖(1 : A)‖ * ‖(1 : A)‖) hpos)⟩

private lemma abs_sub_one_le_norm_sub_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hx : IsSelfAdjoint x) {t : ℝ} (ht : t ∈ spectrum ℝ x) :
    |t - 1| ≤ ‖x - 1‖ := by
  by_cases hnt : Nontrivial A
  · have : NormOneClass A := normOneClass_of_cstar_nontrivial
    have hmem : t - 1 ∈ spectrum ℝ (x - 1) := by
      have hmap := cfc_map_spectrum (fun s : ℝ => s - 1) x (ha := hx)
      have hcfc : cfc (fun s : ℝ => s - 1) x = x - 1 := by
        rw [cfc_sub (f := fun s : ℝ => s) (g := fun _ : ℝ => (1 : ℝ)) x continuousOn_id continuousOn_const]
        change cfc id x - cfc (fun _ : ℝ => (1 : ℝ)) x = x - 1
        rw [cfc_id ℝ x, cfc_const (1 : ℝ) x, map_one]
      rw [hcfc] at hmap
      exact hmap ▸ ⟨t, ht, rfl⟩
    exact spectrum.norm_le_norm_of_mem hmem
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact False.elim (by
      have h0 : x = 0 := Subsingleton.elim _ _
      simp [h0] at ht)

/-- Surjectivity of `K0.map (stdCornerCompact B) : K0 B →+ K0 (CompactOps B (StdHilbert B))`. -/
private lemma unitization_starMap_fst {C₁ C₂ : Type*} [NonUnitalRing C₁] [StarRing C₁]
    [Module ℂ C₁] [IsScalarTower ℂ C₁ C₁] [SMulCommClass ℂ C₁ C₁] [StarModule ℂ C₁]
    [NonUnitalRing C₂] [StarRing C₂] [Module ℂ C₂] [IsScalarTower ℂ C₂ C₂]
    [SMulCommClass ℂ C₂ C₂] [StarModule ℂ C₂]
    (g : C₁ →⋆ₙₐ[ℂ] C₂) (z : Unitization ℂ C₁) :
    (Unitization.starMap g z).fst = z.fst := by
  cases z using Unitization.ind with
  | inl_add_inr c b => simp [map_add, Unitization.algebraMap_eq_inl]

lemma K0_map_stdCornerCompact_surjective :
    Function.Surjective (K0.map (stdCornerCompact B)) := by
  let K := CompactOps B (StdHilbert B)
  intro y
  obtain ⟨d, p, hp, hy⟩ := K0.exists_eq_classOfSubScalar y
  let cMat : Mat d ℂ := mapMat d (unitizationProjHom K) p
  have hcMat : IsStarProjection cMat := IsStarProjection.map hp _
  let kMat : Mat d K := fun i j => (p i j).snd
  have hk_sa : ∀ i j, star (kMat i j) = kMat j i := fun i j =>
    congrArg (fun z : Unitization ℂ K => z.snd) (congrFun (congrFun hp.isSelfAdjoint.star_eq j) i)
  let δ : ℝ := 1 / (30 * ((d : ℝ) ^ 2 + 1))
  have hδpos : 0 < δ := by positivity
  choose nEntry Mentry hMentry using fun i j : Fin d => dense_stdMatEmbed B (kMat i j) hδpos
  let n : ℕ := max 1 (Finset.univ.sup fun q : Fin d × Fin d => nEntry q.1 q.2)
  have hn : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  let Cn := CStarMatrix (Fin n) (Fin n) B
  have hpad : ∀ i j : Fin d, ∃ M' : Cn, ‖kMat i j - stdMatEmbed B n M'‖ < δ := fun i j => by
    have hle : nEntry i j ≤ n := le_trans (Finset.le_sup (f := fun q : Fin d × Fin d => nEntry q.1 q.2)
      (Finset.mem_univ (i, j))) (le_max_right _ _)
    obtain ⟨M', hM'⟩ := stdMatEmbed_pad hle (Mentry i j)
    refine ⟨M', ?_⟩
    rw [hM']; exact hMentry i j
  choose aMat ha_approx using hpad
  let aSa : Mat d Cn := fun i j => (2⁻¹ : ℂ) • (aMat i j + star (aMat j i))
  let φn : Cn →⋆ₙₐ[ℂ] K := stdMatEmbed B n
  let φnU : Unitization ℂ Cn →⋆ₐ[ℂ] Unitization ℂ K := Unitization.starMap φn
  let eCn := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin d) (A := Unitization ℂ Cn)
  let eK := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin d) (A := Unitization ℂ K)
  let _instCFC : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin d) (Fin d) (Unitization ℂ Cn)) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let Φ : CStarMatrix (Fin d) (Fin d) (Unitization ℂ Cn) →⋆ₐ[ℂ]
      CStarMatrix (Fin d) (Fin d) (Unitization ℂ K) :=
    eK.toStarAlgHom.comp ((mapMat d φnU).comp eCn.symm.toStarAlgHom)
  have hΦ_inj : Function.Injective Φ :=
    eK.injective.comp ((mapMat_injective d (Unitization.starMap_injective (stdMatEmbed_injective B n))).comp
      eCn.symm.injective)
  have hΦ_isom : ∀ z, ‖Φ z‖ = ‖z‖ :=
    NonUnitalStarAlgHom.norm_map Φ.toNonUnitalStarAlgHom hΦ_inj
  let x₀Mat : Mat d (Unitization ℂ Cn) := fun i j => Unitization.inl (cMat i j) + Unitization.inr (aSa i j)
  let x₀ := eCn x₀Mat
  let pC := eK p
  have hx₀_sa : IsSelfAdjoint x₀ := by
    apply eCn.symm.injective
    change star (eCn.symm x₀) = eCn.symm x₀
    rw [eCn.symm_apply_apply]
    refine Matrix.ext fun i j => Unitization.ext ?_ ?_
    · change (star (Unitization.inl (cMat j i) + Unitization.inr (aSa j i))).fst =
        (Unitization.inl (cMat i j) + Unitization.inr (aSa i j)).fst
      simp only [star_add, Unitization.fst_add, Unitization.fst_star, Unitization.fst_inl,
        Unitization.fst_inr, add_zero, star_zero]
      exact congrFun (congrFun hcMat.isSelfAdjoint.star_eq i) j
    · change (star (Unitization.inl (cMat j i) + Unitization.inr (aSa j i))).snd =
        (Unitization.inl (cMat i j) + Unitization.inr (aSa i j)).snd
      simp only [Unitization.snd_add, Unitization.snd_star, Unitization.snd_inl,
        Unitization.snd_inr, zero_add]
      dsimp only [aSa]
      rw [smul_add, smul_add, star_add, star_smul, star_smul, star_star, add_comm]
      simp [star_inv₀]
  have hdiff_lt : ‖Φ x₀ - pC‖ < 1 / 30 := by
    have hsum_le : ‖Φ x₀ - pC‖ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(mapMat d φnU x₀Mat - p) i j‖ :=
      cstarMatrix_norm_le_sum (Φ x₀ - pC)
    have hentry : ∀ i j : Fin d, ‖(mapMat d φnU x₀Mat - p) i j‖ < δ := fun i j => by
      have heq : (mapMat d φnU x₀Mat - p) i j = Unitization.inr (φn (aSa i j) - kMat i j) := by
        apply Unitization.ext
        · change (Unitization.starMap φn (Unitization.inl (cMat i j) + Unitization.inr (aSa i j))).fst - (p i j).fst = 0
          rw [map_add, Unitization.starMap_inl, Unitization.algebraMap_eq_inl, Unitization.starMap_inr]
          simp [cMat, mapMat_apply]
        · change (Unitization.starMap φn (Unitization.inl (cMat i j) + Unitization.inr (aSa i j))).snd - (p i j).snd =
            φn (aSa i j) - kMat i j
          rw [map_add, Unitization.starMap_inl, Unitization.algebraMap_eq_inl, Unitization.starMap_inr]
          simp [kMat]
      rw [heq, Unitization.norm_inr]
      have havg : φn (aSa i j) - kMat i j =
          (2⁻¹ : ℂ) • ((φn (aMat i j) - kMat i j) + star (φn (aMat j i) - kMat j i)) := by
        have hkhalf : (2⁻¹ : ℂ) • kMat i j + (2⁻¹ : ℂ) • kMat i j = kMat i j := by
          rw [← add_smul]; norm_num
        change φn ((2⁻¹ : ℂ) • (aMat i j + star (aMat j i))) - kMat i j = _
        rw [map_smul, map_add, map_star, star_sub, hk_sa j i, smul_add, smul_add, smul_sub, smul_sub]
        conv_lhs => rw [← hkhalf]
        abel
      rw [havg, norm_smul, show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
      calc (2⁻¹ : ℝ) * ‖(φn (aMat i j) - kMat i j) + star (φn (aMat j i) - kMat j i)‖
          ≤ (2⁻¹ : ℝ) * (‖φn (aMat i j) - kMat i j‖ + ‖star (φn (aMat j i) - kMat j i)‖) := by
              gcongr; exact norm_add_le _ _
        _ = (2⁻¹ : ℝ) * (‖kMat i j - φn (aMat i j)‖ + ‖kMat j i - φn (aMat j i)‖) := by
              rw [norm_star, norm_sub_rev (φn _), norm_sub_rev (φn _)]
        _ < (2⁻¹ : ℝ) * (δ + δ) := by gcongr; exact ha_approx i j; exact ha_approx j i
        _ = δ := by ring
    calc ‖Φ x₀ - pC‖
        ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(mapMat d φnU x₀Mat - p) i j‖ := hsum_le
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hentry i j).le
      _ = (d : ℝ) ^ 2 * δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ < 1 / 30 := by
            dsimp only [δ]
            have hpos : (0 : ℝ) < 30 * ((d : ℝ) ^ 2 + 1) := by positivity
            rw [mul_one_div, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 30)]
            nlinarith
  have hpC : IsStarProjection pC := IsStarProjection.map hp eK.toStarAlgHom
  have hnorm_pC : ‖pC‖ ≤ 1 := by
    rcases eq_or_lt_of_le (norm_nonneg pC) with h0 | hpos
    · linarith
    · have hsq : ‖pC‖ * ‖pC‖ = ‖pC‖ := by
        rw [← CStarRing.norm_star_mul_self, hpC.isSelfAdjoint.star_eq, hpC.isIdempotentElem.eq]
      exact le_of_mul_le_mul_right (by linarith : ‖pC‖ * ‖pC‖ ≤ 1 * ‖pC‖) hpos
  have hnorm_x₀ : ‖x₀‖ ≤ 1 + 1 / 30 := by
    have : ‖Φ x₀‖ ≤ ‖pC‖ + ‖Φ x₀ - pC‖ := by
      calc ‖Φ x₀‖ = ‖pC + (Φ x₀ - pC)‖ := by rw [add_sub_cancel]
        _ ≤ ‖pC‖ + ‖Φ x₀ - pC‖ := norm_add_le _ _
    rw [hΦ_isom] at this; linarith
  have hquad_lt : ‖x₀ * x₀ - x₀‖ < 2 / 15 := by
    rw [← hΦ_isom, map_sub, map_mul]
    have hsplit : Φ x₀ * Φ x₀ - Φ x₀ =
        (Φ x₀ - pC) * Φ x₀ + pC * (Φ x₀ - pC) - (Φ x₀ - pC) := by
      have hp2 : pC * pC = pC := hpC.isIdempotentElem.eq
      noncomm_ring [hp2]
    rw [hsplit]
    calc ‖(Φ x₀ - pC) * Φ x₀ + pC * (Φ x₀ - pC) - (Φ x₀ - pC)‖
        ≤ ‖(Φ x₀ - pC) * Φ x₀‖ + ‖pC * (Φ x₀ - pC)‖ + ‖Φ x₀ - pC‖ :=
            (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ ‖Φ x₀ - pC‖ * ‖Φ x₀‖ + ‖pC‖ * ‖Φ x₀ - pC‖ + ‖Φ x₀ - pC‖ := by
            gcongr <;> exact norm_mul_le _ _
      _ = ‖Φ x₀ - pC‖ * (‖x₀‖ + ‖pC‖ + 1) := by rw [hΦ_isom]; ring
      _ ≤ ‖Φ x₀ - pC‖ * ((1 + 1 / 30) + 1 + 1) := by gcongr
      _ < (1 / 30) * ((1 + 1 / 30) + 1 + 1) := by gcongr
      _ < 2 / 15 := by norm_num
  have hspec_gap : ∀ t ∈ spectrum ℝ x₀, t ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) ∨ t ∈ Set.Icc (2 / 3 : ℝ) (4 / 3) := by
    intro t ht
    have hmem : t * t - t ∈ spectrum ℝ (x₀ * x₀ - x₀) := by
      have hmap := cfc_map_spectrum (fun s : ℝ => s * s - s) x₀ (ha := hx₀_sa)
      have hcfc : cfc (fun s : ℝ => s * s - s) x₀ = x₀ * x₀ - x₀ := by
        rw [cfc_sub (fun s : ℝ => s * s) (fun s : ℝ => s) x₀ (continuousOn_id.mul continuousOn_id) continuousOn_id,
          cfc_mul (fun s : ℝ => s) (fun s : ℝ => s) x₀ continuousOn_id continuousOn_id,
          show (fun s : ℝ => s) = id from rfl, cfc_id ℝ x₀]
      rw [hcfc] at hmap
      exact hmap ▸ ⟨t, ht, rfl⟩
    have hbd : |t * t - t| < 2 / 15 := by
      by_cases hnt : Nontrivial (CStarMatrix (Fin d) (Fin d) (Unitization ℂ Cn))
      · have : NormOneClass (CStarMatrix (Fin d) (Fin d) (Unitization ℂ Cn)) :=
          normOneClass_of_cstar_nontrivial
        exact (spectrum.norm_le_norm_of_mem hmem).trans_lt hquad_lt
      · rw [not_nontrivial_iff_subsingleton] at hnt
        exact False.elim (by have h0 : x₀ = 0 := Subsingleton.elim _ _; simp [h0] at ht)
    rw [abs_lt] at hbd
    by_cases h1 : t ≤ 1 / 3
    · left; refine ⟨?_, h1⟩; by_contra hlt; push Not at hlt; nlinarith
    · by_cases h2 : 2 / 3 ≤ t
      · right; refine ⟨h2, ?_⟩; by_contra hgt; push Not at hgt; nlinarith
      · exfalso; push Not at h1 h2; nlinarith
  let χ : ℝ → ℝ := fun t => max 0 (min 1 (3 * t - 1))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))
  let q := cfc χ x₀
  have hq : IsStarProjection q := by
    constructor
    · change cfc χ x₀ * cfc χ x₀ = cfc χ x₀
      rw [← cfc_mul χ χ x₀ hχ_cont.continuousOn hχ_cont.continuousOn]
      refine cfc_congr fun t ht => ?_
      rcases hspec_gap t ht with ⟨_, h1⟩ | ⟨h2, _⟩
      · have : χ t = 0 := by dsimp [χ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        simp [this]
      · have : χ t = 1 := by dsimp [χ]; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        simp [this]
    · exact (cfc_nonneg fun t _ => le_max_left _ _).isSelfAdjoint
  have hq_dist : ‖q - x₀‖ ≤ 1 / 3 := by
    have hsub : q - x₀ = cfc (fun t => χ t - t) x₀ := by
      change cfc χ x₀ - x₀ = _
      conv_lhs => arg 2; rw [← cfc_id ℝ x₀]
      exact (cfc_sub χ (fun t => t) x₀ hχ_cont.continuousOn continuousOn_id).symm
    rw [hsub]
    refine norm_cfc_le (by norm_num) fun t ht => ?_
    change |χ t - t| ≤ 1 / 3
    rcases hspec_gap t ht with ⟨h0, h1⟩ | ⟨h2, h3⟩
    · have : χ t = 0 := by dsimp [χ]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [this, zero_sub, abs_neg, abs_le]; constructor <;> linarith
    · have : χ t = 1 := by dsimp [χ]; rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      rw [this, abs_le]; constructor <;> linarith
  have hΦq_dist : ‖Φ q - pC‖ < 1 := by
    calc ‖Φ q - pC‖ = ‖(Φ q - Φ x₀) + (Φ x₀ - pC)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖Φ q - Φ x₀‖ + ‖Φ x₀ - pC‖ := norm_add_le _ _
      _ = ‖q - x₀‖ + ‖Φ x₀ - pC‖ := by rw [← map_sub, hΦ_isom]
      _ < 1 / 3 + 1 / 30 := add_lt_add_of_le_of_lt hq_dist hdiff_lt
      _ < 1 := by norm_num
  have hΦq_proj : IsStarProjection (Φ q) := IsStarProjection.map hq Φ
  obtain ⟨u, _, hu⟩ := exists_unitary_pathComponentOne_conj_of_norm_sub_lt_one hΦq_proj hpC hΦq_dist
  let qMat : Mat d (Unitization ℂ (Mat n B)) :=
    mapMat d (Unitization.starMap (matCStarMatrixStarAlgEquiv B n).symm.toNonUnitalStarAlgHom) (eCn.symm q)
  have hqMat : IsStarProjection qMat := IsStarProjection.map (IsStarProjection.map hq eCn.symm.toStarAlgHom) _
  -- Verify scalar part of q equals scalar part of x₀.
  let sc : CStarMatrix (Fin d) (Fin d) (Unitization ℂ Cn) →⋆ₐ[ℂ]
      CStarMatrix (Fin d) (Fin d) (Unitization ℂ Cn) :=
    eCn.toStarAlgHom.comp ((mapMat d (unitizationScalarHom Cn)).comp eCn.symm.toStarAlgHom)
  have hsc_cont : Continuous sc := by
    refine (AddMonoidHomClass.continuous_of_bound sc.toAddMonoidHom ((d : ℝ) ^ 2) fun z => ?_)
    calc ‖sc z‖ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖unitizationScalarHom Cn (z i j)‖ := cstarMatrix_norm_le_sum (sc z)
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖z‖ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have h1 : ‖unitizationScalarHom Cn (z i j)‖ ≤ ‖z i j‖ := by
                change ‖(Unitization.inl (unitizationProjHom Cn (z i j)) : Unitization ℂ Cn)‖ ≤ ‖z i j‖
                rw [← Unitization.algebraMap_eq_inl]
                have hna : ‖algebraMap ℂ (Unitization ℂ Cn) (unitizationProjHom Cn (z i j))‖ ≤
                    ‖unitizationProjHom Cn (z i j)‖ := by
                  have hnt : Nontrivial (Unitization ℂ Cn) := ⟨⟨Unitization.inl 0, Unitization.inl 1,
                    fun h => zero_ne_one (congrArg (fun w : Unitization ℂ Cn => w.fst) h)⟩⟩
                  have : NormOneClass (Unitization ℂ Cn) := normOneClass_of_cstar_nontrivial
                  exact (norm_algebraMap' (Unitization ℂ Cn) _).le
                exact hna.trans (norm_unitizationProjHom_le (z i j))
              exact h1.trans (cstarMatrix_norm_entry_le z i j)
      _ = (d : ℝ) ^ 2 * ‖z‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsc_q : sc q = sc x₀ := by
    have hmap : sc (cfc χ x₀) = cfc χ (sc x₀) := sc.map_cfc χ x₀ (hf := hχ_cont.continuousOn) (hφ := hsc_cont) (ha := hx₀_sa) (hφa := hx₀_sa.map sc)
    rw [show q = cfc χ x₀ from rfl, hmap]
    let s0 : CStarMatrix (Fin d) (Fin d) (Unitization ℂ Cn) := sc x₀
    have hs0_proj : IsStarProjection s0 := by
      have heq : s0 = eCn (mapMat d (StarAlgHom.ofId ℂ (Unitization ℂ Cn)) cMat) := by
        apply eCn.symm.injective
        refine Matrix.ext fun i j => ?_
        change unitizationScalarHom Cn (x₀Mat i j) = algebraMap ℂ (Unitization ℂ Cn) (cMat i j)
        rw [show algebraMap ℂ (Unitization ℂ Cn) (cMat i j) = Unitization.inl (cMat i j) from rfl]
        dsimp only [x₀Mat]
        rw [map_add]
        have h1 : unitizationScalarHom Cn (Unitization.inl (cMat i j)) = Unitization.inl (cMat i j) := by
          simp [unitizationScalarHom, Unitization.algebraMap_eq_inl]
        have h2 : unitizationScalarHom Cn (Unitization.inr (aSa i j)) = 0 := by
          simp [unitizationScalarHom]
        rw [h1, h2, add_zero]
      rw [heq]
      exact IsStarProjection.map
        (IsStarProjection.map hcMat (mapMat d (StarAlgHom.ofId ℂ (Unitization ℂ Cn)))) eCn.toStarAlgHom
    have hspec01 : ∀ t ∈ spectrum ℝ s0, t = 0 ∨ t = 1 := spectrum_real_isStarProjection hs0_proj
    change cfc χ s0 = s0
    have : cfc χ s0 = cfc (fun t => t) s0 :=
      cfc_congr (a := s0) fun t ht => by
        rcases hspec01 t ht with rfl | rfl <;> norm_num [χ]
    rw [this, show (fun t : ℝ => t) = id from rfl, cfc_id ℝ s0 hs0_proj.isSelfAdjoint]
  let qK : Mat d (Unitization ℂ K) := mapMat d (Unitization.starMap (stdMatEmbedMat B n)) qMat
  have hqK_eq : eK qK = Φ q := by
    apply eK.symm.injective
    refine Matrix.ext fun i j => ?_
    change Unitization.starMap (stdMatEmbedMat B n)
        (Unitization.starMap (matCStarMatrixStarAlgEquiv B n).symm.toNonUnitalStarAlgHom (eCn.symm q i j)) =
      Unitization.starMap φn (eCn.symm q i j)
    rw [← StarAlgHom.comp_apply, ← Unitization.starMap_comp]
    have hcomp : (stdMatEmbedMat B n).comp (matCStarMatrixStarAlgEquiv B n).symm.toNonUnitalStarAlgHom = φn := by
      ext M; rfl
    rw [hcomp]
  have hmv_K : MvNEq qK p := by
    have h := UnitaryEq.mvNEq hΦq_proj ⟨u, hu⟩
    obtain ⟨vC, hv1, hv2⟩ := h
    refine ⟨eK.symm vC, ?_, ?_⟩
    · exact eK.injective (by
        change eK (star (eK.symm vC) * eK.symm vC) = eK qK
        rw [map_mul, map_star, eK.apply_symm_apply, hv1, hqK_eq])
    · exact eK.injective (by
        change eK (eK.symm vC * star (eK.symm vC)) = eK p
        rw [map_mul, map_star, eK.apply_symm_apply, hv2])
  have hy_eq : K0.map (stdMatEmbedMat B n) (K0.classOfSubScalar qMat hqMat) = y := by
    rw [hy, K0.map_classOfSubScalar]
    apply Subtype.ext
    rw [k0ClassOfSubScalar_val, k0ClassOfSubScalar_val]
    have h1 : K0Unital.classOf qK (IsStarProjection.map hqMat _) = K0Unital.classOf p hp :=
      congrArg K0Unital.of (Quotient.sound (ProjZeroEq.of_mvNEq _ hp hmv_K))
    have hsc_K : mapMat d (unitizationScalarHom K) qK = mapMat d (unitizationScalarHom K) p := by
      refine Matrix.ext fun i j => ?_
      have hsc_q_ij : (unitizationScalarHom Cn (eCn.symm q i j)).fst =
          (unitizationScalarHom Cn (x₀Mat i j)).fst :=
        congrArg (fun M : CStarMatrix (Fin d) (Fin d) (Unitization ℂ Cn) => (eCn.symm M i j).fst) hsc_q
      have hfst_q : (qK i j).fst = (eCn.symm q i j).fst := by
        change (Unitization.starMap (stdMatEmbedMat B n)
          (Unitization.starMap (matCStarMatrixStarAlgEquiv B n).symm.toNonUnitalStarAlgHom
            (eCn.symm q i j))).fst = (eCn.symm q i j).fst
        rw [unitization_starMap_fst, unitization_starMap_fst]
      have hsc_x0 : (unitizationScalarHom Cn (x₀Mat i j)).fst = (p i j).fst := by
        change ((Unitization.inl (p i j).fst : Unitization ℂ Cn) + (aSa i j : Unitization ℂ Cn)).fst = (p i j).fst
        simp
      have hc_eq : (eCn.symm q i j).fst = (p i j).fst :=
        (show (eCn.symm q i j).fst = (unitizationScalarHom Cn (eCn.symm q i j)).fst from rfl).trans
          (hsc_q_ij.trans hsc_x0)
      change unitizationScalarHom K (qK i j) = unitizationScalarHom K (p i j)
      rw [unitizationScalarHom_apply, unitizationScalarHom_apply, hfst_q, hc_eq]
    rw [h1]
    congr 1
    exact k0ClassOf_congr hsc_K
  obtain ⟨x, hx⟩ := (K0_map_cornerHom_bijective (B := B) n hn).2 (K0.classOfSubScalar qMat hqMat)
  refine ⟨x, ?_⟩
  rw [← stdMatEmbedMat_comp_cornerHom n hn, K0.map_comp, AddMonoidHom.comp_apply, hx, hy_eq]

/-- Polar partial isometry connecting projections `pn` and `qn` given `y` with
`y * pn = y`, `qn * y = y`, `‖y* y - pn‖ < 1`, and `‖y y* - qn‖ < 1`. -/
private lemma exists_partial_isometry_of_approx {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    {pn qn y : A} (hpn : IsStarProjection pn) (hqn : IsStarProjection qn)
    (hyp : y * pn = y) (hqy : qn * y = y)
    (hleft : ‖star y * y - pn‖ < 1) (hright : ‖y * star y - qn‖ < 1) :
    ∃ u : A, star u * u = pn ∧ u * star u = qn := by
  let a := 1 - pn + star y * y
  have ha_sa : IsSelfAdjoint a :=
    (IsStarProjection.one_sub hpn).isSelfAdjoint.add (IsSelfAdjoint.star_mul_self y)
  have ha_sub_one : ‖a - 1‖ < 1 := by
    have : a - 1 = star y * y - pn := by dsimp [a]; abel
    rw [this]; exact hleft
  have ha_pos_spec : ∀ t ∈ spectrum ℝ a, 0 < t := fun t ht => by
    have hle := abs_sub_one_le_norm_sub_one ha_sa ht
    have hlt := lt_of_le_of_lt hle ha_sub_one
    linarith [(abs_lt.mp hlt).1]
  have hr_cont : ContinuousOn (fun t : ℝ => (√t)⁻¹) (spectrum ℝ a) := fun t ht =>
    (continuousAt_id.sqrt.inv₀ (Real.sqrt_pos.mpr (ha_pos_spec t ht)).ne').continuousWithinAt
  have hinv_cont : ContinuousOn (fun t : ℝ => t⁻¹) (spectrum ℝ a) := fun t ht =>
    (continuousAt_id.inv₀ (ha_pos_spec t ht).ne').continuousWithinAt
  let r := cfc (fun t : ℝ => (√t)⁻¹) a
  let aInv := cfc (fun t : ℝ => t⁻¹) a
  have hr_sa : star r = r := (cfc_predicate (fun t : ℝ => (√t)⁻¹) a).star_eq
  have hr_sq : r * r = aInv := by
    change cfc _ a * cfc _ a = cfc _ a
    rw [← cfc_mul _ _ a hr_cont hr_cont]
    exact cfc_congr fun t ht => by
      have hp := ha_pos_spec t ht
      rw [← mul_inv, Real.mul_self_sqrt hp.le]
  have haInv_mul : aInv * a = 1 := by
    change cfc _ a * a = 1
    conv_lhs => arg 2; rw [← cfc_id ℝ a]
    rw [← cfc_mul _ _ a hinv_cont continuousOn_id, ← cfc_one ℝ a]
    exact cfc_congr fun t ht => by simp [inv_mul_cancel₀ (ha_pos_spec t ht).ne']
  have hrar : r * a * r = 1 := by
    change cfc _ a * a * cfc _ a = 1
    conv_lhs => arg 1; arg 2; rw [← cfc_id ℝ a]
    rw [← cfc_mul (fun t : ℝ => (√t)⁻¹) id a hr_cont continuousOn_id,
        ← cfc_mul (fun x : ℝ => (√x)⁻¹ * id x) (fun t : ℝ => (√t)⁻¹) a
          (hr_cont.mul continuousOn_id) hr_cont, ← cfc_one ℝ a]
    exact cfc_congr fun t ht => by
      have hp := ha_pos_spec t ht
      simp only [Pi.one_apply, id_eq]
      field_simp [(Real.sqrt_pos.mpr hp).ne']
      exact (Real.sq_sqrt hp.le).symm
  have hap : a * pn = star y * y := by
    dsimp [a]
    rw [add_mul, hpn.one_sub_mul_self, zero_add, mul_assoc, hyp]
  have hcomm_pa : Commute pn a := by
    change pn * a = a * pn
    rw [hap]; dsimp [a]
    rw [mul_add, hpn.mul_one_sub_self, zero_add, ← mul_assoc,
      show pn * star y = star y by
        have := congrArg star hyp; simpa [star_mul, hpn.isSelfAdjoint.star_eq] using this]
  have hcomm_pr : Commute pn r := (hcomm_pa.symm.cfc_real _).symm
  let u := y * r
  have hu1 : star u * u = pn := by
    calc star (y * r) * (y * r)
        = r * (star y * y) * r := by rw [star_mul, hr_sa]; simp only [mul_assoc]
      _ = r * (a * pn) * r := by rw [hap]
      _ = r * a * (pn * r) := by simp only [mul_assoc]
      _ = (r * a) * (r * pn) := by rw [hcomm_pr.eq]
      _ = (r * a * r) * pn := by simp only [mul_assoc]
      _ = pn := by rw [hrar, one_mul]
  let b := 1 - qn + y * star y
  have hb_unit : IsUnit b := by
    have hlt : ‖1 - b‖ < 1 := by
      rw [show 1 - b = -(y * star y - qn) by dsimp [b]; abel, norm_neg]; exact hright
    rw [show b = 1 - (1 - b) by abel]
    exact isUnit_one_sub_of_norm_lt_one hlt
  have hqu : qn * (u * star u) = u * star u := by
    change qn * ((y * r) * star (y * r)) = (y * r) * star (y * r)
    rw [← mul_assoc, ← mul_assoc, hqy]
  have huu_yy : (u * star u) * (y * star y) = y * star y := by
    calc ((y * r) * star (y * r)) * (y * star y)
        = y * (r * r) * (star y * y) * star y := by rw [star_mul, hr_sa]; simp only [mul_assoc]
      _ = y * (aInv * (a * pn)) * star y := by rw [hr_sq, hap]; simp only [mul_assoc]
      _ = y * ((aInv * a) * pn) * star y := by simp only [mul_assoc]
      _ = (y * pn) * star y := by rw [haInv_mul, one_mul]
      _ = y * star y := by rw [hyp]
  have hqyy : qn * (y * star y) = y * star y := by rw [← mul_assoc, hqy]
  have hdiff_b : (qn - u * star u) * b = 0 := by
    dsimp [b]
    rw [mul_add, sub_mul, hqn.mul_one_sub_self,
      show (u * star u) * (1 - qn) = 0 by
        have := congrArg star hqu
        rw [star_mul, star_mul, star_star, hqn.isSelfAdjoint.star_eq] at this
        rw [mul_sub, mul_one, this, sub_self],
      sub_zero, zero_add, sub_mul, hqyy, huu_yy, sub_self]
  have hu2 : u * star u = qn := by
    have h0 : qn - u * star u = 0 := by
      have := congrArg (· * Ring.inverse b) hdiff_b
      simpa [mul_assoc, Ring.mul_inverse_cancel b hb_unit] using this
    exact (sub_eq_zero.mp h0).symm
  exact ⟨u, hu1, hu2⟩

/-- Lift a partial isometry in `M_{d+k}((𝒦_B(ℋ_B))⁺)` between the stabilized images
of `p` and `s(p)` to a partial isometry in `M_{d+k}((M_n(B))⁺)`. -/
private lemma exists_mat_partial_isometry_lift {d : ℕ}
    (p : Mat d (Unitization ℂ B)) (hp : IsStarProjection p) (k : ℕ)
    (v : Mat (d + k) (Unitization ℂ (CompactOps B (StdHilbert B))))
    (hv1 : vᴴ * v = diagSum (mapMat d (Unitization.starMap (stdCornerCompact B)) p) 1)
    (hv2 : v * vᴴ = diagSum (mapMat d (Unitization.starMap (stdCornerCompact B))
      (mapMat d (unitizationScalarHom B) p)) 1) :
    ∃ (n : ℕ) (hn : 0 < n) (uMat : Mat (d + k) (Unitization ℂ (Mat n B))),
      uMatᴴ * uMat = diagSum (mapMat d (Unitization.starMap (cornerHom n hn)) p) 1 ∧
      uMat * uMatᴴ = diagSum (mapMat d (Unitization.starMap (cornerHom n hn))
        (mapMat d (unitizationScalarHom B) p)) 1 := by
  let K := CompactOps B (StdHilbert B)
  let ι := stdCornerCompact B
  let ιU := Unitization.starMap ι
  let sB := unitizationScalarHom B
  let eK := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (d + k)) (A := Unitization ℂ K)
  let vC := eK v
  let δ : ℝ := 1 / (4 * (‖vC‖ + 1) * (((d + k : ℕ) : ℝ) ^ 2 + 1))
  have hδpos : 0 < δ := by positivity
  choose nEntry Mentry hMentry using fun i j : Fin (d + k) => dense_stdMatEmbed B (v i j).snd hδpos
  let n : ℕ := max 1 (Finset.univ.sup fun q : Fin (d + k) × Fin (d + k) => nEntry q.1 q.2)
  have hn : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  let Cn := CStarMatrix (Fin n) (Fin n) B
  have hpad : ∀ i j : Fin (d + k), ∃ M' : Cn, ‖(v i j).snd - stdMatEmbed B n M'‖ < δ := fun i j => by
    have hle : nEntry i j ≤ n := le_trans (Finset.le_sup (f := fun q : Fin (d + k) × Fin (d + k) => nEntry q.1 q.2)
      (Finset.mem_univ (i, j))) (le_max_right _ _)
    obtain ⟨M', hM'⟩ := stdMatEmbed_pad hle (Mentry i j)
    refine ⟨M', ?_⟩; rw [hM']; exact hMentry i j
  choose wEntry hwEntry using hpad
  let wMat : Mat (d + k) (Unitization ℂ Cn) :=
    fun i j => Unitization.inl (v i j).fst + Unitization.inr (wEntry i j)
  let eCn := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin (d + k)) (A := Unitization ℂ Cn)
  let φn := stdMatEmbed B n
  let Φ : CStarMatrix (Fin (d + k)) (Fin (d + k)) (Unitization ℂ Cn) →⋆ₐ[ℂ]
      CStarMatrix (Fin (d + k)) (Fin (d + k)) (Unitization ℂ K) :=
    eK.toStarAlgHom.comp ((mapMat (d + k) (Unitization.starMap φn)).comp eCn.symm.toStarAlgHom)
  have hΦ_inj : Function.Injective Φ :=
    eK.injective.comp ((mapMat_injective (d + k) (Unitization.starMap_injective (stdMatEmbed_injective B n))).comp
      eCn.symm.injective)
  have hΦ_isom : ∀ z, ‖Φ z‖ = ‖z‖ :=
    NonUnitalStarAlgHom.norm_map Φ.toNonUnitalStarAlgHom hΦ_inj
  let cHomCn : B →⋆ₙₐ[ℂ] Cn := (matToCStarMatrixNU B n).comp (cornerHom n hn)
  have hφn_cHom : φn.comp cHomCn = ι := stdMatEmbedMat_comp_cornerHom n hn
  let pnMat : Mat (d + k) (Unitization ℂ Cn) := diagSum (mapMat d (Unitization.starMap cHomCn) p) 1
  let qnMat : Mat (d + k) (Unitization ℂ Cn) := diagSum (mapMat d (Unitization.starMap cHomCn) (mapMat d sB p)) 1
  let pn := eCn pnMat
  let qn := eCn qnMat
  have hpn_proj : IsStarProjection pn :=
    IsStarProjection.map (isStarProjection_diagSum (IsStarProjection.map hp _) (IsStarProjection.one _)) eCn.toStarAlgHom
  have hqn_proj : IsStarProjection qn :=
    IsStarProjection.map (isStarProjection_diagSum (IsStarProjection.map (IsStarProjection.map hp _) _)
      (IsStarProjection.one _)) eCn.toStarAlgHom
  have hΦpn : Φ pn = star vC * vC := by
    have h1 : mapMat (d + k) (Unitization.starMap φn) pnMat = diagSum (mapMat d ιU p) 1 := by
      simp only [pnMat, diagSum_mapMat, map_one]
      congr 1; refine Matrix.ext fun i j => ?_
      change Unitization.starMap φn (Unitization.starMap cHomCn (p i j)) = ιU (p i j)
      rw [← StarAlgHom.comp_apply, ← Unitization.starMap_comp, hφn_cHom]
    apply eK.symm.injective
    change eK.symm (eK (mapMat (d + k) (Unitization.starMap φn) (eCn.symm (eCn pnMat)))) =
      eK.symm (star (eK v) * eK v)
    rw [eCn.symm_apply_apply, h1, eK.symm_apply_apply, map_mul, map_star, eK.symm_apply_apply]
    exact hv1.symm
  have hΦqn : Φ qn = vC * star vC := by
    have h1 : mapMat (d + k) (Unitization.starMap φn) qnMat = diagSum (mapMat d ιU (mapMat d sB p)) 1 := by
      simp only [qnMat, diagSum_mapMat, map_one]
      congr 1; refine Matrix.ext fun i j => ?_
      change Unitization.starMap φn (Unitization.starMap cHomCn (sB (p i j))) = ιU (sB (p i j))
      rw [← StarAlgHom.comp_apply, ← Unitization.starMap_comp, hφn_cHom]
    apply eK.symm.injective
    change eK.symm (eK (mapMat (d + k) (Unitization.starMap φn) (eCn.symm (eCn qnMat)))) =
      eK.symm (eK v * star (eK v))
    rw [eCn.symm_apply_apply, h1, eK.symm_apply_apply, map_mul, map_star, eK.symm_apply_apply]
    exact hv2.symm
  let w := eCn wMat
  let y := qn * w * pn
  let ε : ℝ := 1 / (4 * (‖vC‖ + 1))
  have hεpos : 0 < ε := by positivity
  have hΦw_lt : ‖Φ w - vC‖ < ε := by
    calc ‖Φ w - vC‖
        ≤ ∑ i : Fin (d + k), ∑ j : Fin (d + k), ‖(mapMat (d + k) (Unitization.starMap φn) wMat - v) i j‖ :=
            cstarMatrix_norm_le_sum (Φ w - vC)
      _ ≤ ∑ _i : Fin (d + k), ∑ _j : Fin (d + k), δ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              have heq : (mapMat (d + k) (Unitization.starMap φn) wMat - v) i j =
                  Unitization.inr (φn (wEntry i j) - (v i j).snd) := by
                apply Unitization.ext
                · change (Unitization.starMap φn (Unitization.inl (v i j).fst + Unitization.inr (wEntry i j))).fst -
                    (v i j).fst = 0
                  rw [map_add, Unitization.starMap_inl, Unitization.algebraMap_eq_inl, Unitization.starMap_inr]
                  simp
                · change (Unitization.starMap φn (Unitization.inl (v i j).fst + Unitization.inr (wEntry i j))).snd -
                    (v i j).snd = φn (wEntry i j) - (v i j).snd
                  rw [map_add, Unitization.starMap_inl, Unitization.algebraMap_eq_inl, Unitization.starMap_inr]
                  simp
              rw [heq, Unitization.norm_inr, norm_sub_rev]
              exact (hwEntry i j).le
      _ = ((d + k : ℕ) : ℝ) ^ 2 * δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ < ε := by
            dsimp only [δ, ε]
            have hpos : (0 : ℝ) < 4 * (‖vC‖ + 1) * (((d + k : ℕ) : ℝ) ^ 2 + 1) := by positivity
            have hpos2 : (0 : ℝ) < 4 * (‖vC‖ + 1) := by positivity
            rw [mul_one_div, div_lt_div_iff₀ hpos hpos2, one_mul, mul_comm (((d + k : ℕ) : ℝ) ^ 2) _]
            exact mul_lt_mul_of_pos_left (lt_add_one _) hpos2
  have hΦy_lt : ‖Φ y - vC‖ < ε := by

    have hvp : vC * (star vC * vC) = vC := mul_star_mul_self_eq_self (hΦpn ▸ IsStarProjection.map hpn_proj Φ)
    have hqv : (vC * star vC) * vC = vC := by
      have := mul_star_mul_self_eq_self (v := star vC) (by rw [star_star]; exact hΦqn ▸ IsStarProjection.map hqn_proj Φ)
      have hst := congrArg star this; simpa [star_mul, star_star] using hst
    have hqv_p : Φ qn * vC * Φ pn = vC := by rw [hΦqn, hΦpn, hqv, hvp]
    have hsub : Φ y - vC = Φ qn * (Φ w - vC) * Φ pn := by
      change Φ (qn * w * pn) - vC = _; rw [map_mul, map_mul, mul_sub, sub_mul, hqv_p]
    rw [hsub]
    calc ‖Φ qn * (Φ w - vC) * Φ pn‖
        ≤ ‖Φ qn * (Φ w - vC)‖ * ‖Φ pn‖ := norm_mul_le _ _
      _ ≤ (‖Φ qn‖ * ‖Φ w - vC‖) * ‖Φ pn‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ (1 * ‖Φ w - vC‖) * 1 := by
            gcongr
            · exact isStarProjection_norm_le_one (IsStarProjection.map hqn_proj Φ)
            · exact isStarProjection_norm_le_one (IsStarProjection.map hpn_proj Φ)
      _ = ‖Φ w - vC‖ := by ring
      _ < ε := hΦw_lt
  have hΦy_norm : ‖Φ y‖ ≤ ‖vC‖ + ε := by
    calc ‖Φ y‖ = ‖vC + (Φ y - vC)‖ := by rw [add_sub_cancel]
      _ ≤ ‖vC‖ + ‖Φ y - vC‖ := norm_add_le _ _
      _ ≤ ‖vC‖ + ε := by linarith
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [norm_nonneg vC]
  have hy_left_lt : ‖star y * y - pn‖ < 1 := by
    rw [← hΦ_isom, map_sub, map_mul, map_star, hΦpn]
    have hsplit : star (Φ y) * Φ y - star vC * vC =
        star (Φ y - vC) * Φ y + star vC * (Φ y - vC) := by rw [star_sub, sub_mul, mul_sub]; abel
    rw [hsplit]
    calc ‖star (Φ y - vC) * Φ y + star vC * (Φ y - vC)‖
        ≤ ‖star (Φ y - vC)‖ * ‖Φ y‖ + ‖star vC‖ * ‖Φ y - vC‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = ‖Φ y - vC‖ * (‖Φ y‖ + ‖vC‖) := by rw [norm_star, norm_star]; ring
      _ < ε * (2 * ‖vC‖ + ε) :=
          mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hΦy_lt (by linarith) (norm_nonneg _) (by positivity)
      _ ≤ ε * (2 * (‖vC‖ + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by dsimp only [ε]; field_simp; ring
      _ < 1 := by norm_num
  have hy_right_lt : ‖y * star y - qn‖ < 1 := by
    rw [← hΦ_isom, map_sub, map_mul, map_star, hΦqn]
    have hsplit : Φ y * star (Φ y) - vC * star vC =
        (Φ y - vC) * star (Φ y) + vC * star (Φ y - vC) := by rw [star_sub, sub_mul, mul_sub]; abel
    rw [hsplit]
    calc ‖(Φ y - vC) * star (Φ y) + vC * star (Φ y - vC)‖
        ≤ ‖Φ y - vC‖ * ‖star (Φ y)‖ + ‖vC‖ * ‖star (Φ y - vC)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ = ‖Φ y - vC‖ * (‖Φ y‖ + ‖vC‖) := by rw [norm_star, norm_star]; ring
      _ < ε * (2 * ‖vC‖ + ε) :=
          mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hΦy_lt (by linarith) (norm_nonneg _) (by positivity)
      _ ≤ ε * (2 * (‖vC‖ + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by dsimp only [ε]; field_simp; ring
      _ < 1 := by norm_num
  have hyp : y * pn = y := by dsimp [y]; rw [mul_assoc, hpn_proj.isIdempotentElem.eq]
  have hqy : qn * y = y := by dsimp [y]; rw [← mul_assoc, ← mul_assoc, hqn_proj.isIdempotentElem.eq]
  obtain ⟨u, hu1, hu2⟩ := exists_partial_isometry_of_approx hpn_proj hqn_proj hyp hqy hy_left_lt hy_right_lt
  -- Pull back partial isometry u to Mat (d + k) (Unitization ℂ (Mat n B))!
  let uMat : Mat (d + k) (Unitization ℂ (Mat n B)) :=
    mapMat (d + k) (Unitization.starMap (matCStarMatrixStarAlgEquiv B n).symm.toNonUnitalStarAlgHom) (eCn.symm u)
  let pMat' : Mat (d + k) (Unitization ℂ (Mat n B)) := diagSum (mapMat d (Unitization.starMap (cornerHom n hn)) p) 1
  let qMat' : Mat (d + k) (Unitization ℂ (Mat n B)) := diagSum (mapMat d (Unitization.starMap (cornerHom n hn)) (mapMat d sB p)) 1
  let pull : CStarMatrix (Fin (d + k)) (Fin (d + k)) (Unitization ℂ Cn) →⋆ₐ[ℂ] Mat (d + k) (Unitization ℂ (Mat n B)) :=
    (mapMat (d + k) (Unitization.starMap (matCStarMatrixStarAlgEquiv B n).symm.toNonUnitalStarAlgHom)).comp eCn.symm.toStarAlgHom
  have hpull_pn : pull pn = pMat' := by
    change mapMat (d + k) _ pnMat = pMat'
    simp only [pnMat, pMat', diagSum_mapMat, map_one]
    refine congrArg (fun M => diagSum M 1) (Matrix.ext fun i j => ?_)
    change Unitization.starMap _ (Unitization.starMap cHomCn (p i j)) =
      Unitization.starMap (cornerHom n hn) (p i j)
    rw [← StarAlgHom.comp_apply, ← Unitization.starMap_comp]; rfl
  have hpull_qn : pull qn = qMat' := by
    change mapMat (d + k) _ qnMat = qMat'
    simp only [qnMat, qMat', diagSum_mapMat, map_one]
    refine congrArg (fun M => diagSum M 1) (Matrix.ext fun i j => ?_)
    change Unitization.starMap _ (Unitization.starMap cHomCn (sB (p i j))) =
      Unitization.starMap (cornerHom n hn) (sB (p i j))
    rw [← StarAlgHom.comp_apply, ← Unitization.starMap_comp]; rfl
  have hv1' : uMatᴴ * uMat = pMat' := by
    change star (pull u) * pull u = pMat'
    rw [← map_star, ← map_mul, hu1, hpull_pn]
  have hv2' : uMat * uMatᴴ = qMat' := by
    change pull u * star (pull u) = qMat'
    rw [← map_star, ← map_mul, hu2, hpull_qn]

  exact ⟨n, hn, uMat, hv1', hv2'⟩

/-- Injectivity of `K0.map (stdCornerCompact B) : K0 B →+ K0 (CompactOps B (StdHilbert B))`. -/
lemma K0_map_stdCornerCompact_injective :
    Function.Injective (K0.map (stdCornerCompact B)) := by
  let K := CompactOps B (StdHilbert B)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨d, p, hp, hx_eq⟩ := K0.exists_eq_classOfSubScalar x
  let ι := stdCornerCompact B
  let ιU := Unitization.starMap ι
  let sB := unitizationScalarHom B
  have hpι : IsStarProjection (mapMat d ιU p) := IsStarProjection.map hp (mapMat d ιU)
  have hps : IsStarProjection (mapMat d sB p) := IsStarProjection.map hp (mapMat d sB)
  have hpsι : IsStarProjection (mapMat d ιU (mapMat d sB p)) := IsStarProjection.map hps (mapMat d ιU)
  have hcls : K0Unital.classOf (mapMat d ιU p) hpι =
      K0Unital.classOf (mapMat d ιU (mapMat d sB p)) hpsι := by
    have h0 : (K0.map ι x).1 = 0 := congrArg Subtype.val hx
    rw [hx_eq, K0.map_classOfSubScalar] at h0
    have hsc : mapMat d (unitizationScalarHom K) (mapMat d ιU p) = mapMat d ιU (mapMat d sB p) :=
      Matrix.ext fun i j => congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap B ι)) (p i j)
    have h0' : K0Unital.classOf (mapMat d ιU p) hpι -
        K0Unital.classOf (mapMat d (unitizationScalarHom K) (mapMat d ιU p))
          (IsStarProjection.map hpι (mapMat d (unitizationScalarHom K))) = 0 := by
      exact h0
    exact (sub_eq_zero.mp h0').trans (k0ClassOf_congr hsc)
  obtain ⟨k, v, hv1, hv2⟩ := (K0Unital.classOf_eq_iff_exists_add_one hpι hpsι).mp hcls
  obtain ⟨n, hn, uMat, hv1', hv2'⟩ :=
    exists_mat_partial_isometry_lift p hp k v hv1 hv2
  let cHom := Unitization.starMap (cornerHom (A := B) n hn)
  have hpc : IsStarProjection (mapMat d cHom p) := IsStarProjection.map hp (mapMat d cHom)
  have hpsc : IsStarProjection (mapMat d cHom (mapMat d sB p)) := IsStarProjection.map hps (mapMat d cHom)
  have heq_cls : K0Unital.classOf (mapMat d cHom p) hpc =
      K0Unital.classOf (mapMat d cHom (mapMat d sB p)) hpsc :=
    (K0Unital.classOf_eq_iff_exists_add_one hpc hpsc).mpr ⟨k, uMat, hv1', hv2'⟩
  have hmap0 : K0.map (cornerHom n hn) x = 0 := by
    rw [hx_eq, K0.map_classOfSubScalar]
    apply Subtype.ext
    have hsc : mapMat d (unitizationScalarHom (Mat n B)) (mapMat d cHom p) =
        mapMat d cHom (mapMat d sB p) :=
      Matrix.ext fun i j =>
        congrFun (congrArg DFunLike.coe (unitizationScalarHom_comp_starMap B (cornerHom n hn))) (p i j)
    have hval1 : ∀ (q : Mat d (Unitization ℂ (Mat n B))) (hq : IsStarProjection q),
        (K0.classOfSubScalar q hq).1 = K0Unital.classOf q hq -
          K0Unital.classOf (mapMat d (unitizationScalarHom (Mat n B)) q)
            (IsStarProjection.map hq (mapMat d (unitizationScalarHom (Mat n B)))) := fun _ _ => rfl
    rw [hval1]
    exact sub_eq_zero.mpr (heq_cls.trans (k0ClassOf_congr hsc.symm))
  exact (K0_map_cornerHom_bijective (B := B) n hn).1 (by rw [hmap0, map_zero])

/-- **Stability of `K₀` under compact operators on `ℋ_B`** (Kasparov / Blackadar / Rørdam):
`K₀(𝒦_B(ℋ_B)) ≃+ K₀(B)`, with inverse induced by `stdCornerCompact B`. -/
noncomputable def K0.compactEquiv (B : Type*) [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] :
    K0 (CompactOps B (StdHilbert B)) ≃+ K0 B :=
  (AddEquiv.ofBijective (K0.map (stdCornerCompact B))
    ⟨K0_map_stdCornerCompact_injective, K0_map_stdCornerCompact_surjective⟩).symm

lemma K0.compactEquiv_symm_eq_map (B : Type*) [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] :
    (K0.compactEquiv B).symm.toAddMonoidHom = K0.map (stdCornerCompact B) := rfl

end K0CompactEquiv


end TruthMines.Core.OperatorTheory.OperatorAlgebras.KKTheory
