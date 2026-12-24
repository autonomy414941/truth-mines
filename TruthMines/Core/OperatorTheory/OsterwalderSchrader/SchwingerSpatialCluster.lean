module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerSpatialTranslation
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RealTrace

/-! Actual E4 on collision-flat primitive Schwinger tests and its
weak-mixing consequence in the original OS Hilbert space. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- Corrected E4 on the original collision-flat reflected products.
The two vacuum coefficients are the corresponding one-word Euclidean
evaluations. No condition is imposed on a choice of contact extension. -/
def FlatSpatialClustering (S : FlatScalarFamily) : Prop :=
  ∀ (x y : PositiveWord PUnit) (a : Euclidean4) (ha : a 0=0), a≠0 →
    Tendsto (fun t : ℝ=>flatPair S (Finsupp.single x 1)
      (Finsupp.single (spatialWord (t • a) (by simp [ha]) y) 1))
      atTop (𝓝 (flatPair S (Finsupp.single x 1) (Finsupp.single (vacuumWord PUnit) 1) *
        flatPair S (Finsupp.single (vacuumWord PUnit) 1) (Finsupp.single y 1)))

/-- Positive-word matrix element convergence is the primitive E4 on
exactly the original tests. -/
theorem intrinsicSpatial_word_cluster {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hR : PrimitiveOSRealSliceData S h)
    (hE4 : FlatSpatialClustering S)
    (x y : PositiveWord PUnit) (a : Euclidean4) (ha : a 0=0) (hne : a≠0) :
    let Q := FormDomain.quantize (schwingerForm F h.reflected)
    let Ω := intrinsicVacuum_reflected h.reflectedTimeData
    Tendsto (fun t : ℝ=>inner ℂ (Q (Finsupp.single x 1))
      (intrinsicSpatialUnitary h.reflectedTimeData (t • a) (by simp [ha]) (Q (Finsupp.single y 1))))
      atTop (𝓝 (inner ℂ (Q (Finsupp.single x 1)) Ω * inner ℂ Ω (Q (Finsupp.single y 1)))) := by
  dsimp only
  simp_rw [intrinsicSpatialUnitary_q,spatialPolynomial,realizePolynomial_single,one_smul,
    intrinsicVacuum_reflected,FormDomain.inner_quantize]
  change Tendsto (fun t : ℝ=>schwingerPair F (Finsupp.single x 1)
    (Finsupp.single (spatialWord (t • a) (by simp [ha]) y) 1)) atTop
    (𝓝 (schwingerPair F (Finsupp.single x 1) (Finsupp.single (vacuumWord PUnit) 1) *
      schwingerPair F (Finsupp.single (vacuumWord PUnit) 1) (Finsupp.single y 1)))
  simp_rw [schwingerPair_eq_flatPair_of_extension hR.extension]
  exact hE4 x y a ha hne

theorem intrinsicSpatial_polynomial_cluster {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hR : PrimitiveOSRealSliceData S h)
    (hE4 : FlatSpatialClustering S)
    (p q : TestPolynomial PUnit) (a : Euclidean4) (ha : a 0=0) (hne : a≠0) :
    let Q := FormDomain.quantize (schwingerForm F h.reflected)
    let Ω := intrinsicVacuum_reflected h.reflectedTimeData
    Tendsto (fun t : ℝ=>inner ℂ (Q p)
      (intrinsicSpatialUnitary h.reflectedTimeData (t • a) (by simp [ha]) (Q q)))
      atTop (𝓝 (inner ℂ (Q p) Ω * inner ℂ Ω (Q q))) := by
  dsimp only
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p r hp hr =>
    simpa only [map_add,inner_add_left,add_mul] using hp.add hr
  | single x b =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q r hq hr =>
      simpa only [map_add,inner_add_right,mul_add] using hq.add hr
    | single y c =>
      have e₁ : Finsupp.single x b=b • Finsupp.single x 1 := by simp
      have e₂ : Finsupp.single y c=c • Finsupp.single y 1 := by simp
      rw [e₁,e₂]
      simp only [map_smul,inner_smul_left,inner_smul_right]
      convert ((intrinsicSpatial_word_cluster h hR hE4 x y a ha hne).const_mul (star b)).const_mul c using 1 <;>
        simp only [Complex.star_def] <;> ring

/-- The uniform error bound for vacuum-subtracted matrix coefficients
is independent of the translation parameter. It is the ordinary
isometric estimate on the same physical Hilbert space. -/
private theorem connected_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : H≃ₗᵢ[ℂ]H) (Ω x y p q : H) (hΩ : ‖Ω‖=1) :
    ‖(inner ℂ x (V y)-inner ℂ x Ω*inner ℂ Ω y)-
      (inner ℂ p (V q)-inner ℂ p Ω*inner ℂ Ω q)‖ ≤
      2*(‖x-p‖*‖y‖+‖p‖*‖y-q‖) := by
  have e₁ : inner ℂ x (V y)-inner ℂ p (V q)=
      inner ℂ (x-p) (V y)+inner ℂ p (V (y-q)) := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    ring
  have e₂ : inner ℂ x Ω*inner ℂ Ω y-inner ℂ p Ω*inner ℂ Ω q=
      inner ℂ (x-p) Ω*inner ℂ Ω y+inner ℂ p Ω*inner ℂ Ω (y-q) := by
    rw [inner_sub_left,inner_sub_right]
    ring
  have e : (inner ℂ x (V y)-inner ℂ x Ω*inner ℂ Ω y)-
      (inner ℂ p (V q)-inner ℂ p Ω*inner ℂ Ω q)=
      (inner ℂ x (V y)-inner ℂ p (V q))-
        (inner ℂ x Ω*inner ℂ Ω y-inner ℂ p Ω*inner ℂ Ω q) := by ring
  rw [e,e₁,e₂]
  apply (norm_sub_le _ _).trans
  have h₁ : ‖inner ℂ (x-p) (V y)+inner ℂ p (V (y-q))‖≤
      ‖x-p‖*‖y‖+‖p‖*‖y-q‖ := by
    refine (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) |>.trans ?_)
    rw [V.norm_map,V.norm_map]
  have h₂ : ‖inner ℂ (x-p) Ω*inner ℂ Ω y+inner ℂ p Ω*inner ℂ Ω (y-q)‖≤
      ‖x-p‖*‖y‖+‖p‖*‖y-q‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine add_le_add ?_ ?_
    · simpa [hΩ] using mul_le_mul (norm_inner_le_norm (x-p) Ω)
        (norm_inner_le_norm Ω y) (norm_nonneg _) (by positivity)
    · simpa [hΩ] using mul_le_mul (norm_inner_le_norm p Ω)
        (norm_inner_le_norm Ω (y-q)) (norm_nonneg _) (by positivity)
  linarith

/-- Genuine reflected E4 implies weak mixing on the full OS Hilbert
space; approximation by actual quantized positive words is uniform
in the translation parameter. -/
theorem intrinsicSpatial_weak_cluster {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hR : PrimitiveOSRealSliceData S h)
    (hE4 : FlatSpatialClustering S)
    (x y : Hilb h.reflectedTimeData) (a : Euclidean4) (ha : a 0=0) (hne : a≠0) :
    Tendsto (fun t : ℝ=>inner ℂ x (intrinsicSpatialUnitary h.reflectedTimeData (t • a) (by simp [ha]) y))
      atTop (𝓝 (inner ℂ x (intrinsicVacuum_reflected h.reflectedTimeData)*
        inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) y)) := by
  let Q := FormDomain.quantize (schwingerForm F h.reflected)
  let Ω := intrinsicVacuum_reflected h.reflectedTimeData
  let V (t : ℝ) := intrinsicSpatialUnitary h.reflectedTimeData (t • a) (by simp [ha])
  have hΩ : ‖Ω‖=1 := intrinsicVacuum_norm_reflected h.reflectedTimeData
  have hD := FormDomain.denseRange_quantize (schwingerForm F h.reflected)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min 1 (ε/(8*(1+‖x‖+‖y‖)))
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨p,hp⟩ := hD.exists_dist_lt x hδ
  obtain ⟨q,hq⟩ := hD.exists_dist_lt y hδ
  have hp' : ‖x-Q p‖<δ := by simpa [Q,dist_eq_norm,dist_comm,norm_sub_rev] using hp
  have hq' : ‖y-Q q‖<δ := by simpa [Q,dist_eq_norm,dist_comm,norm_sub_rev] using hq
  have hPn : ‖Q p‖≤‖x‖+1 := by
    have ht : ‖Q p‖≤‖x‖+‖x-Q p‖ := norm_le_norm_add_norm_sub x (Q p)
    linarith [min_le_left (1:ℝ) (ε/(8*(1+‖x‖+‖y‖)))]
  have hbd (t : ℝ) := connected_error (V t) Ω x y (Q p) (Q q) hΩ
  have ht := intrinsicSpatial_polynomial_cluster h hR hE4 p q a ha hne
  filter_upwards [(Metric.tendsto_nhds.mp ht) (ε/2) (by positivity)] with t ht
  rw [dist_eq_norm] at ht ⊢
  change ‖inner ℂ x (V t y)-inner ℂ x Ω*inner ℂ Ω y‖<ε
  have hsmall : 2*(‖x-Q p‖*‖y‖+‖Q p‖*‖y-Q q‖)<ε/2 := by
    have h₁ : ‖x-Q p‖*‖y‖≤δ*‖y‖:=mul_le_mul_of_nonneg_right hp'.le (norm_nonneg _)
    have h₂ : ‖Q p‖*‖y-Q q‖≤(‖x‖+1)*δ:=
      mul_le_mul hPn hq'.le (norm_nonneg _) (by positivity)
    have hδb : δ*(1+‖x‖+‖y‖)≤ε/8 := by
      have hh := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (ε/(8*(1+‖x‖+‖y‖)))) (by positivity : 0≤1+‖x‖+‖y‖)
      have hne : 1+‖x‖+‖y‖≠0 := by positivity
      dsimp [δ]
      calc
        _≤(ε/(8*(1+‖x‖+‖y‖)))*(1+‖x‖+‖y‖) := hh
        _=ε/8 := by field_simp
    nlinarith
  have he : inner ℂ x (V t y)-inner ℂ x Ω*inner ℂ Ω y =
      ((inner ℂ x (V t y)-inner ℂ x Ω*inner ℂ Ω y)-
      (inner ℂ (Q p) (V t (Q q))-inner ℂ (Q p) Ω*inner ℂ Ω (Q q)))+
      (inner ℂ (Q p) (V t (Q q))-inner ℂ (Q p) Ω*inner ℂ Ω (Q q)) := by ring
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith [hbd t,hsmall,ht])

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
