module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.GrowthModes
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteDensity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function MeasureTheory LineDeriv
open scoped BigOperators SchwartzMap Topology ContDiff NNReal ENNReal InnerProductSpace FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open Set Filter LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas

private theorem canonical_coord_apply {n : ℕ} (x : Tuples n) (i : Fin n) (j : Fin 4) :
    canonicalAbsoluteCoords n x (finProdFinEquiv (i,j)) = x i j := by
  change (flat n x) (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = x i j
  rw [Equiv.symm_apply_apply]
  rfl

private theorem canonical_coord_norm {n : ℕ} (x : Tuples n) :
    ‖canonicalAbsoluteCoords n x‖ ≤ (((n*4:ℕ):ℝ)+1)*‖x‖ := by
  change ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv) (flat n x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((flat n).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (flat_layout_norm_le n) (norm_nonneg x))

/-- A genuinely quantitative Schwartz mask on a physical absolute cube.
Its derivative order and radial size are explicit, and no anonymous
finite-order bound is used. -/
theorem exists_absolute_quantitative_mask {n : ℕ} (X : Tuples n) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ a : Test n, tsupport (a : Tuples n → ℂ) ⊆ Metric.closedBall X (8*ε) ∧
      EqOn (a : Tuples n → ℂ) (fun _ => 1) (Metric.ball X ε) ∧
      ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (a : Tuples n → ℂ) x‖ ≤
        (((n*4:ℕ):ℝ)*(((n*4:ℕ):ℝ)+1)*((N:ℝ)+1)/ε)^k := by
  let d := n*4
  obtain ⟨φ,hφS,hφP,hφD⟩ := exists_cell_cutoff d N
  let Q := canonicalAbsoluteCoords n
  let r := 1/(10*ε)
  have hr : 0 < r := by dsimp [r]; positivity
  let L : Tuples n ≃L[ℝ] Eucl d :=
    Q.trans ((LinearEquiv.smulOfNeZero ℝ (Eucl d) r hr.ne').toContinuousLinearEquiv)
  let c : Eucl d := WithLp.toLp 2 (fun _ => (1/2:ℝ))
  let b := c-L X
  let a := affinePull L b φ
  have hc (x : Tuples n) (i : Fin n) (j : Fin 4) :
      10*(L x+b) (finProdFinEquiv (i,j))-5 = (x-X) i j / ε := by
    have hL : L x+b = c+L (x-X) := by dsimp only [b]; rw [map_sub]; abel
    rw [hL]
    change 10*((1/2:ℝ)+r*Q (x-X) (finProdFinEquiv (i,j)))-5 = _
    rw [canonical_coord_apply]
    dsimp only [r]
    field_simp
    ring
  refine ⟨a,?_ ,?_ ,?_⟩
  · change tsupport (affinePull L b φ : Tuples n → ℂ) ⊆ _
    rw [affinePull_tsupport]
    intro x hx
    have hh := hφS hx
    rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [PiLp.norm_eq_of_L2]
    apply (Real.sqrt_le_left (by positivity)).2
    have hC (j : Fin 4) : ‖(x-X) i j‖ ≤ 4*ε := by
      have he := hh (finProdFinEquiv (i,j))
      rw [hc] at he
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hε] at *
      exact (div_le_iff₀ hε).1 he
    calc
      _ ≤ ∑ _j : Fin 4, (4*ε)^2 :=
        Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hC j) 2)
      _ = _ := by simp; ring
  · intro x hx
    rw [Metric.mem_ball,dist_eq_norm] at hx
    change affinePull L b φ x = 1
    rw [affinePull_apply]
    apply hφP
    intro i
    obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [hc,abs_div,abs_of_pos hε,div_lt_one hε]
    exact (PiLp.norm_apply_le ((x-X) p) q).trans_lt ((norm_le_pi_norm (x-X) p).trans_lt hx)
  · intro k hk x
    have hL : ‖L.toContinuousLinearMap‖ ≤ r*((d:ℝ)+1) := by
      apply L.toContinuousLinearMap.opNorm_le_bound (by positivity)
      intro y
      change ‖r • Q y‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hr.le,mul_assoc]
      exact mul_le_mul_of_nonneg_left (canonical_coord_norm y) hr.le
    have hφ : ContDiff ℝ ∞ (fun y => φ (y+b)) := φ.smooth'.comp (contDiff_id.add contDiff_const)
    have he : (a : Tuples n → ℂ) = (fun y => φ (y+b)) ∘ L.toContinuousLinearMap :=
      funext (affinePull_apply L b φ)
    rw [he,L.toContinuousLinearMap.iteratedFDeriv_comp_right hφ x (by simp),
      iteratedFDeriv_comp_add_right]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    refine (mul_le_mul (hφD k hk _) (pow_le_pow_left₀ (norm_nonneg _) hL _)
      (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    dsimp only [r,d]
    congr 1
    field_simp

/-- Positive-time windows with a uniform gap have explicit fixed masks
through the full degree required by E0′. -/
theorem exists_quantitative_positive_mask {n : ℕ} (X : Tuples n) {τ : ℝ} (hτ : 0 < τ)
    (h₁ : ∀ i, τ ≤ X i 0) (h₂ : ∀ i j, i < j → τ ≤ X j 0-X i 0) (N : ℕ) :
    ∃ a : Test n, tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x} ∧
      tsupport (a : Tuples n → ℂ) ⊆ Metric.closedBall X (τ/4) ∧
      EqOn (a : Tuples n → ℂ) (fun _ => 1) (Metric.ball X (τ/32)) ∧
      ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (a : Tuples n → ℂ) x‖ ≤
        (32*((n*4:ℕ):ℝ)*(((n*4:ℕ):ℝ)+1)*((N:ℝ)+1)/τ)^k := by
  obtain ⟨a,hs,hp,hD⟩ := exists_absolute_quantitative_mask X
    (show 0 < τ/32 by positivity) N
  have he : 8*(τ/32) = τ/4 := by ring
  rw [he] at hs
  refine ⟨a,?_ ,hs,hp,fun k hk x => ?_⟩
  · intro x hx
    have hnorm : ‖x-X‖ ≤ τ/4 := Metric.mem_closedBall.1 (hs hx)
    have hδ (i : Fin n) : |x i 0-X i 0| ≤ τ/4 :=
      (PiLp.norm_apply_le ((x-X) i) 0).trans ((norm_le_pi_norm (x-X) i).trans hnorm)
    constructor
    · intro i
      linarith [h₁ i,(abs_le.mp (hδ i)).1]
    · intro i j hij
      linarith [h₂ i j hij,(abs_le.mp (hδ i)).2,(abs_le.mp (hδ j)).1]
  · convert hD k hk x using 1
    congr 1
    field_simp

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open Set Filter LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ForwardAtlas

private theorem leftCut_sub_norm {m n : ℕ} (x X : Tuples (m+n)) :
    ‖(cutL x : Tuples m)-cutL X‖ ≤ ‖x-X‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change ‖timeFlip (x (Fin.castAdd n i.rev)) - timeFlip (X (Fin.castAdd n i.rev))‖ ≤ _
  rw [← map_sub timeFlip,LinearIsometryEquiv.norm_map]
  exact norm_le_pi_norm (x-X) _

private theorem rightCut_sub_norm {m n : ℕ} (x X : Tuples (m+n)) :
    ‖(cutR x : Tuples n)-cutR X‖ ≤ ‖x-X‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact norm_le_pi_norm (x-X) (Fin.natAdd m i)

theorem reflected_pair_centred_support {m n : ℕ} (X : Tuples (m+n))
    (a : Test m) (b : Test n) {r : ℝ} (hr : 0 ≤ r)
    (ha : tsupport (a : Tuples m → ℂ) ⊆ Metric.closedBall (cutL X) r)
    (hb : tsupport (b : Tuples n → ℂ) ⊆ Metric.closedBall (cutR X) r) :
    tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ) ⊆ Metric.closedBall X r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hp : reflectedTestPair timeFlip a b x ≠ 0 := hx
  rw [reflectedTestPair_apply,mul_ne_zero_iff] at hp
  have hL : ‖(cutL x : Tuples m)-cutL X‖ ≤ r := by
    rw [← dist_eq_norm]
    apply ha (subset_tsupport a _)
    intro he
    apply hp.1
    change star (a (cutL x : Tuples m)) = 0
    rw [he,star_zero]
  have hR : ‖(cutR x : Tuples n)-cutR X‖ ≤ r := by
    rw [← dist_eq_norm]
    exact hb (subset_tsupport b hp.2)
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hr]
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hh := (norm_le_pi_norm ((cutL x : Tuples m)-cutL X) i.rev).trans hL
    change ‖timeFlip (x (Fin.castAdd n i.rev.rev))-timeFlip (X (Fin.castAdd n i.rev.rev))‖ ≤ r at hh
    change ‖x (Fin.castAdd n i)-X (Fin.castAdd n i)‖ ≤ r
    simpa only [Fin.rev_rev,← map_sub timeFlip,LinearIsometryEquiv.norm_map] using hh
  · exact (norm_le_pi_norm ((cutR x : Tuples n)-cutR X) i).trans hR

/-- The actual two reflected masks have one quantitative fundamental box.
Both masks use the full E0′ derivative orders chosen by the caller. -/
theorem calibrated_physical_cut_geometry {m n : ℕ} (Y : Tuples (m+n)) {τ : ℝ} (hτ : 0 < τ)
    (hL₁ : ∀ i : Fin m, τ ≤ cutL Y i 0)
    (hL₂ : ∀ i j : Fin m, i < j → τ ≤ cutL Y j 0-cutL Y i 0)
    (hR₁ : ∀ i : Fin n, τ ≤ cutR Y i 0)
    (hR₂ : ∀ i j : Fin n, i < j → τ ≤ cutR Y j 0-cutR Y i 0)
    (N₁ N₂ : ℕ) :
    let K := Metric.closedBall Y (τ/64)
    ∃ (a : Test m) (b : Test n)
      (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4)) (α : Eucl ((m+n)*4)),
      (tsupport (a : Tuples m → ℂ) ⊆ {x | PositiveTimeChamber x}) ∧
      (tsupport (b : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x}) ∧
      (tsupport (a : Tuples m → ℂ) ⊆ Metric.closedBall (cutL Y) (τ/4)) ∧
      (tsupport (b : Tuples n → ℂ) ⊆ Metric.closedBall (cutR Y) (τ/4)) ∧
      (∀ j ≤ N₁, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples m → ℂ) x‖ ≤
        (32*((m*4:ℕ):ℝ)*(((m*4:ℕ):ℝ)+1)*((N₁:ℝ)+1)/τ)^j) ∧
      (∀ j ≤ N₂, ∀ x, ‖iteratedFDeriv ℝ j (b : Tuples n → ℂ) x‖ ≤
        (32*((n*4:ℕ):ℝ)*(((n*4:ℕ):ℝ)+1)*((N₂:ℝ)+1)/τ)^j) ∧
      (∀ x ∈ K, reflectedTestPair timeFlip a b x = 1) ∧
      (∀ x, L x = τ • x) ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ τ⁻¹ ∧
      {x | L x+α ∈ (canonicalAbsoluteCoords (m+n)) ''
        (K ∪ tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ))} ⊆
        {x | ∀ i, x i ∈ Ioo (0:ℝ) 1} := by
  intro K
  obtain ⟨a,ha,haS,haP,haJ⟩ := exists_quantitative_positive_mask (cutL Y) hτ hL₁ hL₂ N₁
  obtain ⟨b,hb,hbS,hbP,hbJ⟩ := exists_quantitative_positive_mask (cutR Y) hτ hR₁ hR₂ N₂
  let d := (m+n)*4
  let Q := canonicalAbsoluteCoords (m+n)
  let L : Eucl d ≃L[ℝ] Eucl d :=
    (LinearEquiv.smulOfNeZero ℝ (Eucl d) τ hτ.ne').toContinuousLinearEquiv
  let c : Eucl d := WithLp.toLp 2 (fun _ => (1/2:ℝ))
  let α := Q Y-L c
  refine ⟨a,b,L,α,ha,hb,haS,hbS,haJ,hbJ,?_ ,fun _ => rfl,?_ ,?_⟩
  · intro x hx
    have hxN : ‖x-Y‖ ≤ τ/64 := Metric.mem_closedBall.1 hx
    rw [reflectedTestPair_apply]
    have ha' : cutL x ∈ Metric.ball (cutL Y : Tuples m) (τ/32) := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact (leftCut_sub_norm x Y).trans_lt (hxN.trans_lt (by linarith))
    have hb' : cutR x ∈ Metric.ball (cutR Y : Tuples n) (τ/32) := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact (rightCut_sub_norm x Y).trans_lt (hxN.trans_lt (by linarith))
    change star (a (cutL x))*b (cutR x) = 1
    rw [haP ha',hbP hb',star_one,mul_one]
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hτ.le)
    intro x
    change ‖τ⁻¹ • x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hτ.le)]
  · rintro x ⟨z,hz,he⟩ i
    have hz' : ‖z-Y‖ ≤ τ/4 := by
      rcases hz with hz | hz
      · exact (Metric.mem_closedBall.1 hz).trans (by linarith)
      · exact Metric.mem_closedBall.1 (reflected_pair_centred_support Y a b
          (show 0 ≤ τ/4 by positivity) haS hbS hz)
    have he' : Q (z-Y) = L (x-c) := by
      change Q z = L x+α at he
      rw [map_sub,map_sub,he]
      dsimp only [α]
      abel
    obtain ⟨ij,rfl⟩ := finProdFinEquiv.surjective i
    have hi : ‖Q (z-Y) (finProdFinEquiv ij)‖ ≤ τ/4 := by
      rw [canonical_coord_apply]
      exact (PiLp.norm_apply_le ((z-Y) ij.1) ij.2).trans
        ((norm_le_pi_norm (z-Y) ij.1).trans hz')
    rw [he'] at hi
    change ‖τ*(x (finProdFinEquiv ij)-1/2)‖ ≤ τ/4 at hi
    rw [norm_mul,Real.norm_of_nonneg hτ.le,Real.norm_eq_abs] at hi
    have hb' : |x (finProdFinEquiv ij)-1/2| ≤ (1/4:ℝ) := by
      apply (mul_le_mul_iff_right₀ hτ).mp
      convert hi using 1 <;> ring
    exact ⟨by linarith [(abs_le.1 hb').1],by linarith [(abs_le.1 hb').2]⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
open Set Filter LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.TestedDirectionTranslation

theorem chartPoint_dist_preserved {m n : ℕ} (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (x y : Tuples (m+n)) :
    dist (chartPoint Q a s x) (chartPoint Q a s y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : chartPoint Q a s x - chartPoint Q a s y = slotRotation (m+n) Q (x-y) := by
    rw [chartPoint,chartPoint,map_sub]
    abel
  rw [he]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa only [slotRotation_apply,LinearIsometryEquiv.norm_map] using norm_le_pi_norm (x-y) i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa only [slotRotation_apply,LinearIsometryEquiv.norm_map] using
      norm_le_pi_norm (slotRotation (m+n) Q (x-y)) i

/-- The exact real advance in the rotated chart has an explicit lower
margin. Positivity of each block and its internal time gaps hold at the
same calibrated scale, including the two central slots. -/
theorem calibrated_rotated_cut_center {m n : ℕ}
    (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (X : Tuples ((m+1)+(n+1))) {τ R : ℝ}
    (hτ : 0 < τ) (hR : 0 ≤ R)
    (hX : ∀ i, ‖X i‖ ≤ R)
    (hGap : ∀ i j, i < j → τ ≤ (Q (X j)) 0-(Q (X i)) 0) :
    ∃ (a : Euclidean4) (s : ℝ), τ/4 ≤ s ∧ s ≤ R/2 ∧ ‖a‖ ≤ R ∧
      let Y := chartPoint (m := m+1) (n := n+1) Q a s X
      (∀ i, ‖Y i‖ ≤ (5/2:ℝ)*R) ∧
      (∀ i : Fin (m+1), τ/4 ≤ cutL Y i 0) ∧
      (∀ i j : Fin (m+1), i < j → τ/4 ≤ cutL Y j 0-cutL Y i 0) ∧
      (∀ i : Fin (n+1), τ/4 ≤ cutR Y i 0) ∧
      (∀ i j : Fin (n+1), i < j → τ/4 ≤ cutR Y j 0-cutR Y i 0) := by
  let l := (Q (X (Fin.castAdd (n+1) (Fin.last m)))) 0
  let r := (Q (X (Fin.natAdd (m+1) (0 : Fin (n+1))))) 0
  have hlr : τ ≤ r-l := hGap _ _ (show (Fin.castAdd (n+1) (Fin.last m)) <
    Fin.natAdd (m+1) (0 : Fin (n+1)) by simp [Fin.lt_def])
  have hb (i) : |(Q (X i)) 0| ≤ R := by
    have hh := (PiLp.norm_apply_le (Q (X i)) 0).trans (show ‖Q (X i)‖ ≤ R by simpa using hX i)
    rwa [Real.norm_eq_abs] at hh
  have hl : |l| ≤ R := hb _
  have hr : |r| ≤ R := hb _
  let a := timeVector (-(l+r)/2)
  let s := (r-l)/4
  have hs : 0 < s := by dsimp [s]; linarith
  have hsR : s ≤ R/2 := by
    dsimp only [s]
    linarith [(abs_le.mp hr).2,(abs_le.mp hl).1]
  have ha : ‖a‖ ≤ R := by
    dsimp only [a]
    rw [timeVector_norm,abs_le]
    constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hl).1,(abs_le.mp hl).2]
  refine ⟨a,s,by dsimp only [s]; linarith,hsR,ha,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro i
    have hm : ‖shiftSecondBlock (m+1) (n+1) s i‖ ≤ s := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [shiftSecondBlock,Fin.append_left,norm_zero,hs.le]
      · rw [shiftSecondBlock,Fin.append_right,timeVector_norm,abs_of_pos hs]
    change ‖Q (X i)+(a-shiftSecondBlock (m+1) (n+1) s i)‖ ≤ _
    have hu : ‖Q (X i)‖ ≤ R := by simpa using hX i
    have hv := norm_sub_le a (shiftSecondBlock (m+1) (n+1) s i)
    linarith [norm_add_le (Q (X i)) (a-shiftSecondBlock (m+1) (n+1) s i)]
  · intro i
    change τ/4 ≤ timeFlip (chartPoint Q a s X (Fin.castAdd (n+1) i.rev)) 0
    simp only [timeFlip_apply,chartPoint_left_time,eq_self,ite_true]
    have h₀ : a 0 = -(l+r)/2 := by simp [a,timeVector,EuclideanSpace.single]
    rw [h₀]
    have hle : (Q (X (Fin.castAdd (n+1) i.rev))) 0 ≤ l := by
      by_cases hj : i.rev = Fin.last m
      · simp [hj,l]
      · have hh := hGap _ _ (show (Fin.castAdd (n+1) i.rev) < Fin.castAdd (n+1) (Fin.last m) by
          have h := lt_of_le_of_ne (Fin.le_last i.rev) hj
          simpa only [Fin.lt_def,Fin.val_castAdd] using h)
        change τ ≤ l-(Q (X (Fin.castAdd (n+1) i.rev))) 0 at hh
        linarith
    linarith
  · intro i j hij
    change τ/4 ≤ timeFlip (chartPoint Q a s X (Fin.castAdd (n+1) j.rev)) 0 -
      timeFlip (chartPoint Q a s X (Fin.castAdd (n+1) i.rev)) 0
    simp only [timeFlip_apply,chartPoint_left_time,eq_self,ite_true]
    have hh := hGap _ _ (show (Fin.castAdd (n+1) j.rev) < Fin.castAdd (n+1) i.rev by
      simpa only [Fin.lt_def,Fin.val_castAdd] using (show j.rev < i.rev from Fin.rev_lt_rev.2 hij))
    linarith
  · intro i
    change τ/4 ≤ chartPoint Q a s X (Fin.natAdd (m+1) i) 0
    rw [chartPoint_right_time]
    have h₀ : a 0 = -(l+r)/2 := by simp [a,timeVector,EuclideanSpace.single]
    rw [h₀]
    have hle : r ≤ (Q (X (Fin.natAdd (m+1) i))) 0 := by
      by_cases hj : i = 0
      · simp [hj,r]
      · have hh := hGap _ _ ((Fin.natAdd_lt_natAdd_iff (m+1)).2 (Fin.pos_iff_ne_zero.2 hj))
        change τ ≤ (Q (X (Fin.natAdd (m+1) i))) 0-r at hh
        linarith
    dsimp only [s]
    linarith
  · intro i j hij
    change τ/4 ≤ chartPoint Q a s X (Fin.natAdd (m+1) j) 0 -
      chartPoint Q a s X (Fin.natAdd (m+1) i) 0
    rw [chartPoint_right_time,chartPoint_right_time]
    have hh := hGap _ _ ((Fin.natAdd_lt_natAdd_iff (m+1)).2 hij)
    linarith

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RotatedCut
