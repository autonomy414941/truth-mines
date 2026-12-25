module
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology NNReal ENNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ComplexGerms

abbrev ComplexCoords (d : ℕ) := Fin d → ℂ

def embedReal {d : ℕ} (x : Eucl d) : ComplexCoords d := fun i => (x i : ℂ)
def realProjection {d : ℕ} (z : ComplexCoords d) : Eucl d :=
  WithLp.toLp 2 fun i => (z i).re

private def extendCoeff {d k : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin k => Eucl d) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => ComplexCoords d) ℂ :=
  ∑ a : Fin k → Fin d,
    p (fun i => EuclideanSpace.basisFun (Fin d) ℝ (a i)) •
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
        (fun i => (ContinuousLinearMap.proj (a i) : ComplexCoords d →L[ℂ] ℂ))

private theorem extendCoeff_real {d k : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin k => Eucl d) ℂ)
    (v : Fin k → Eucl d) :
    extendCoeff p (fun i => embedReal (v i)) = p v := by
  classical
  have hv : v = fun i => ∑ j : Fin d, v i j • EuclideanSpace.basisFun (Fin d) ℝ j :=
    funext fun i => by
      simpa only [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v i)).symm
  have hp : p v = ∑ a : Fin k → Fin d,
      (∏ i, v i (a i)) • p (fun i => EuclideanSpace.basisFun (Fin d) ℝ (a i)) := by
    conv_lhs => rw [hv]
    rw [show p (fun i => ∑ j : Fin d, v i j • EuclideanSpace.basisFun (Fin d) ℝ j) =
      ∑ a : Fin k → Fin d, p (fun i => v i (a i) • EuclideanSpace.basisFun (Fin d) ℝ (a i)) from
      p.toMultilinearMap.map_sum _]
    apply Finset.sum_congr rfl
    intro a _
    exact p.toMultilinearMap.map_smul_univ _ _
  rw [hp]
  simp only [extendCoeff, sum_apply,
    smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply, embedReal]
  apply Finset.sum_congr rfl
  intro a _
  -- use map_prod for Complex.ofRealHom, Real scalar action on C, commutativity.
  change p _ * (∏ i, (v i (a i) : ℂ)) = (∏ i, v i (a i)) • p _
  rw [Complex.real_smul, Complex.ofReal_prod, mul_comm]

private theorem extendCoeff_norm_le {d k : ℕ}
    (p : ContinuousMultilinearMap ℝ (fun _ : Fin k => Eucl d) ℂ) :
    ‖extendCoeff p‖ ≤ ((d:ℝ)+1)^k * ‖p‖ := by
  classical
  have hProj (j : Fin d) : ‖(ContinuousLinearMap.proj j : ComplexCoords d →L[ℂ] ℂ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa using norm_le_pi_norm z j
  unfold extendCoeff
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin k → Fin d, ‖p‖ := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul]
      have hB : ‖p (fun i => EuclideanSpace.basisFun (Fin d) ℝ (a i))‖ ≤ ‖p‖ := by
        refine (p.le_opNorm _).trans ?_
        apply mul_le_of_le_one_right (norm_nonneg _)
        simp [EuclideanSpace.basisFun_apply, PiLp.norm_single]
      have hComp : ‖(ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
        (fun i => (ContinuousLinearMap.proj (a i) : ComplexCoords d →L[ℂ] ℂ))‖ ≤ 1 := by
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul]
        simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (g:=fun _ : Fin k => (1:ℝ))
          (fun _ _ => norm_nonneg _) (fun i _ => hProj (a i))
      exact (mul_le_of_le_one_right (norm_nonneg _) hComp).trans hB
    _ = (d:ℝ)^k * ‖p‖ := by
      simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)



private theorem norm_embedReal_lower {d : ℕ} (x : Eucl d) :
    ‖x‖ ≤ ((d:ℝ)+1)*‖embedReal x‖ := by
  rw [PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_left (by positivity)).2
  have hc (i : Fin d) : ‖x i‖ ≤ ‖embedReal x‖ := by
    simpa [embedReal] using norm_le_pi_norm (embedReal x) i
  calc
    _ ≤ ∑ _i : Fin d, ‖embedReal x‖^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) _
    _ = (d:ℝ)*‖embedReal x‖^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ (d:ℝ) by positivity]) (by positivity)

private theorem embedReal_sub {d : ℕ} (x y : Eucl d) :
    embedReal (x-y) = embedReal x-embedReal y := by
  funext i
  simp [embedReal,PiLp.sub_apply]

/-- A real analytic germ on the genuine finite Euclidean coordinates has
a holomorphic extension on a positive-radius complex polydisc. -/
theorem real_germ_complex_extension {d : ℕ} {f : Eucl d → ℂ} {x : Eucl d}
    (h : AnalyticAt ℝ f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ComplexCoords d → ℂ,
      AnalyticOnNhd ℂ G (Metric.ball (embedReal x) δ) ∧
      ∀ y : Eucl d, embedReal y ∈ Metric.ball (embedReal x) δ → G (embedReal y) = f y := by
  obtain ⟨p,r,hp⟩ := h
  obtain ⟨ρ,hρ0,hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ : 0 < ρ := by exact_mod_cast hρ0
  obtain ⟨C,hC,hP⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
  let q : FormalMultilinearSeries ℂ (ComplexCoords d) ℂ := fun k => extendCoeff (p k)
  let δ : ℝ≥0 := ρ/((d:ℝ≥0)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hMul : ((d:ℝ)+1)*(δ:ℝ) = (ρ:ℝ) := by
    dsimp [δ]
    push_cast
    field_simp
  have hQ : (δ:ℝ≥0∞) ≤ q.radius := by
    refine q.le_radius_of_bound C fun k => ?_
    calc
      _ ≤ (((d:ℝ)+1)^k*‖p k‖)*(δ:ℝ)^k :=
        mul_le_mul_of_nonneg_right (extendCoeff_norm_le (p k)) (by positivity)
      _ = ‖p k‖*(ρ:ℝ)^k := by
        rw [← hMul,mul_pow]
        ring
      _ ≤ C := hP k
  have hδ' : 0 < (δ:ℝ≥0∞) := by exact_mod_cast hδ
  let G := fun z : ComplexCoords d => q.sum (z-embedReal x)
  have hg := ((q.hasFPowerSeriesOnBall (hδ'.trans_le hQ)).mono hδ' hQ).comp_sub (embedReal x)
  refine ⟨δ,by exact_mod_cast hδ,G,?_,fun y hy => ?_⟩
  · simpa [G,Metric.eball_coe] using hg.analyticOnNhd
  · have hyC : ‖embedReal y-embedReal x‖ < (δ:ℝ) := by
      simpa [Metric.mem_ball,dist_eq_norm] using hy
    have hyR : ‖y-x‖ < (ρ:ℝ) := by
      calc
        _ ≤ ((d:ℝ)+1)*‖embedReal (y-x)‖ := norm_embedReal_lower _
        _ < ((d:ℝ)+1)*(δ:ℝ) := by rw [embedReal_sub]; gcongr
        _ = _ := hMul
    have hyρ : y-x ∈ Metric.eball (0 : Eucl d) (ρ:ℝ≥0∞) := by
      simpa [Metric.eball_coe,Metric.mem_ball,dist_zero_right] using hyR
    have hy' := Metric.eball_subset_eball hρr.le hyρ
    have hreal := hp.sum hy'
    rw [show x+(y-x)=y by abel] at hreal
    change q.sum (embedReal y-embedReal x) = f y
    rw [← embedReal_sub,hreal]
    unfold FormalMultilinearSeries.sum
    exact tsum_congr fun k => extendCoeff_real (p k) (fun _ => y-x)


private theorem complex_identity_real_slice {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hG : AnalyticOnNhd ℂ G U) (r : ℝ)
    (hr : (r:ℂ) ∈ U) (he : ∀ t : ℝ, (t:ℂ) ∈ U → F t = G t) :
    Set.EqOn F G U := by
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU (r:ℂ) hr
  let b (n : ℕ) : ℝ := (ε/2)*(1/((n:ℝ)+1))
  let z (n : ℕ) : ℂ := ((r+b n:ℝ):ℂ)
  have hb0 (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hbε (n : ℕ) : b n < ε := by
    have h1 : 1/((n:ℝ)+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [show (0:ℝ) ≤ n by positivity]
    calc
      _ ≤ (ε/2)*1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < _ := by linarith
  have hB : Filter.Tendsto b Filter.atTop (𝓝 0) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε/2))
  have hZ : Filter.Tendsto z Filter.atTop (𝓝 (r:ℂ)) := by
    have hR : Filter.Tendsto (fun n => r+b n) Filter.atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add hB
    exact (Complex.continuous_ofReal.tendsto r).comp hR
  refine hF.eqOn_of_preconnected_of_mem_closure hG hconn hr ?_
  apply mem_closure_of_tendsto hZ
  apply Filter.Eventually.of_forall
  intro n
  have hzU : z n ∈ U := by
    apply hεU
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖((r+b n:ℝ):ℂ)-(r:ℂ)‖ < ε
    rw [← Complex.ofReal_sub,add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (hb0 n).le]
    exact hbε n
  refine ⟨he _ hzU,?_⟩
  intro hn
  have hh : r+b n = r := by
    simpa only [Set.mem_singleton_iff,z,Complex.ofReal_re] using congrArg Complex.re (Set.mem_singleton_iff.mp hn)
  linarith [hb0 n]

open Set

private def switched {d : ℕ} (s : Finset (Fin d)) (z : ComplexCoords d) : ComplexCoords d :=
  fun i => if i ∈ s then z i else ((z i).re:ℂ)

private theorem switched_ball {d : ℕ} (s : Finset (Fin d)) (z : ComplexCoords d)
    (x : Eucl d) {r : ℝ} (hr : 0 < r) (hz : z ∈ Metric.ball (embedReal x) r) :
    switched s z ∈ Metric.ball (embedReal x) r := by
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr] at hz ⊢
  intro i
  by_cases hi : i∈s
  · simpa [switched,hi] using hz i
  · change ‖switched s z i - embedReal x i‖ < r
    rw [show switched s z i = ((z i).re:ℂ) by simp [switched,hi],embedReal]
    have h : ‖((z i).re:ℂ) - (x i:ℂ)‖ ≤ ‖z i-(x i:ℂ)‖ := by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      simpa using Complex.abs_re_le_norm (z i-(x i:ℂ))
    exact h.trans_lt (hz i)

private theorem update_ball {d : ℕ} {z : ComplexCoords d} {x : Eucl d} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ Metric.ball (embedReal x) r) (i : Fin d)
    (w : ℂ) (hw : w ∈ Metric.ball (embedReal x i) r) :
    Function.update z i w ∈ Metric.ball (embedReal x) r := by
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr] at hz ⊢
  intro j
  by_cases h : j=i
  · subst j
    simpa [Metric.mem_ball,dist_eq_norm] using hw
  · simpa [Function.update_of_ne h] using hz j

private theorem coordinate_ball {d : ℕ} {z : ComplexCoords d} {x : Eucl d} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ Metric.ball (embedReal x) r) (i : Fin d) :
    z i ∈ Metric.ball (embedReal x i) r := by
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr] at hz
  simpa [Metric.mem_ball,dist_eq_norm] using hz i

private theorem update_analytic {d : ℕ} (z : ComplexCoords d) (i : Fin d) (w : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => Function.update z i u) w := by
  let A : ℂ →L[ℂ] ComplexCoords d :=
    ContinuousLinearMap.pi fun j => if j=i then ContinuousLinearMap.id ℂ ℂ else 0
  have h : (fun u : ℂ => Function.update z i u) =
      fun u => A u + Function.update z i 0 := by
    funext u j
    by_cases hj : j=i <;> simp [A,hj,Function.update]
  rw [h]
  exact (A.analyticAt w).add analyticAt_const

/-- Genuine identity on overlapping real-centered complex polydiscs. The
argument is one complex coordinate at a time; no false multivariate
accumulation-point principle is used. -/
theorem complex_polydisc_real_overlap {d : ℕ} {x y : Eucl d} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) {F G : ComplexCoords d → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball (embedReal x) r))
    (hG : AnalyticOnNhd ℂ G (Metric.ball (embedReal y) s))
    (he : ∀ v : Eucl d, embedReal v ∈ Metric.ball (embedReal x) r →
      embedReal v ∈ Metric.ball (embedReal y) s → F (embedReal v) = G (embedReal v)) :
    Set.EqOn F G (Metric.ball (embedReal x) r ∩ Metric.ball (embedReal y) s) := by
  classical
  let B := Metric.ball (embedReal x) r ∩ Metric.ball (embedReal y) s
  have hsw (J : Finset (Fin d)) (z : ComplexCoords d) (hz : z ∈ B) :
      switched J z ∈ B := ⟨switched_ball J z x hr hz.1,switched_ball J z y hs hz.2⟩
  have hJ (J : Finset (Fin d)) : ∀ z ∈ B, F (switched J z) = G (switched J z) := by
    induction J using Finset.induction_on with
    | empty =>
      intro z hz
      have hE : switched ∅ z = embedReal (realProjection z) := by
        funext i
        simp [switched,embedReal,realProjection]
      rw [hE]
      exact he (realProjection z) (hE ▸ (hsw ∅ z hz).1) (hE ▸ (hsw ∅ z hz).2)
    | @insert i J hi ih =>
      intro z hz
      let U := Metric.ball (embedReal x i) r ∩ Metric.ball (embedReal y i) s
      let τ := fun w : ℂ => Function.update (switched J z) i w
      have ht (w : ℂ) (hw : w∈U) : τ w ∈ B :=
        ⟨update_ball hr (hsw J z hz).1 i w hw.1,update_ball hs (hsw J z hz).2 i w hw.2⟩
      have hU : IsOpen U := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hc : IsPreconnected U := by
        exact (convex_ball _ _).inter (convex_ball _ _) |>.isPreconnected
      have hFr : AnalyticOnNhd ℂ (fun w => F (τ w)) U :=
        fun w hw => (hF _ (ht w hw).1).comp (update_analytic (switched J z) i w)
      have hGr : AnalyticOnNhd ℂ (fun w => G (τ w)) U :=
        fun w hw => (hG _ (ht w hw).2).comp (update_analytic (switched J z) i w)
      have hreal : ((z i).re:ℂ) ∈ U := by
        have h0 : switched J z i = ((z i).re:ℂ) := by simp [switched,hi]
        rw [← h0]
        exact ⟨coordinate_ball hr (hsw J z hz).1 i,coordinate_ball hs (hsw J z hz).2 i⟩
      have hEq (t : ℝ) (hU : (t:ℂ) ∈ U) : F (τ t) = G (τ t) := by
        let z' := Function.update z i (t:ℂ)
        have hz' : z' ∈ B := ⟨update_ball hr hz.1 i t hU.1,update_ball hs hz.2 i t hU.2⟩
        have he' : switched J z' = τ t := by
          funext j
          by_cases hj : j=i
          · subst j
            simp [switched,hi,τ,z']
          · simp [switched,Function.update_of_ne hj,τ,z']
        rw [← he']
        exact ih z' hz'
      have hout : z i ∈ U := ⟨coordinate_ball hr hz.1 i,coordinate_ball hs hz.2 i⟩
      have heq := complex_identity_real_slice hU hc hFr hGr (z i).re hreal hEq hout
      have hE : switched (insert i J) z = τ (z i) := by
        funext j
        by_cases hj : j=i
        · subst j; simp [switched,τ]
        · simp [switched,τ,hj]
      rw [hE]
      exact heq
  intro z hz
  have hE : switched Finset.univ z = z := by funext i; simp [switched]
  rw [← hE]
  exact hJ Finset.univ z hz


/-- A real analytic function on a real coordinate region is the real
restriction of a genuine holomorphic function on an open complex neighbourhood.
Local complex extensions agree on their real-centered polydisc overlaps. -/
theorem real_analytic_complex_neighborhood {d : ℕ} {U : Set (Eucl d)} {f : Eucl d → ℂ}
    (h : AnalyticOnNhd ℝ f U) :
    ∃ V : Set (ComplexCoords d), IsOpen V ∧ embedReal '' U ⊆ V ∧
      ∃ G : ComplexCoords d → ℂ, AnalyticOnNhd ℂ G V ∧
        ∀ x ∈ U, G (embedReal x) = f x := by
  classical
  choose r hr G hG hReal using fun i : U => real_germ_complex_extension (h i.val i.property)
  let V := ⋃ i : U, Metric.ball (embedReal i.val) (r i)
  let sel (z : V) : U := Classical.choose (mem_iUnion.mp z.property)
  have hsel (z : V) : z.val ∈ Metric.ball (embedReal (sel z).val) (r (sel z)) :=
    Classical.choose_spec (mem_iUnion.mp z.property)
  let H := fun z : ComplexCoords d => if hz : z∈V then G (sel ⟨z,hz⟩) z else 0
  have hAgree (i : U) : EqOn H (G i) (Metric.ball (embedReal i.val) (r i)) := by
    intro z hz
    have hzV : z∈V := mem_iUnion.mpr ⟨i,hz⟩
    change (if hp : z∈V then G (sel ⟨z,hp⟩) z else 0) = G i z
    rw [dite_eq_left hzV]
    let j := sel ⟨z,hzV⟩
    exact complex_polydisc_real_overlap (hr j) (hr i) (hG j) (hG i)
      (fun v h₁ h₂ => (hReal j v h₁).trans (hReal i v h₂).symm)
      ⟨hsel ⟨z,hzV⟩,hz⟩
  refine ⟨V,isOpen_iUnion (fun _ => Metric.isOpen_ball),?_,H,?_,?_⟩
  · rintro z ⟨x,hx,rfl⟩
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  · intro z hz
    let i := sel ⟨z,hz⟩
    have hzi : z∈Metric.ball (embedReal i.val) (r i) := hsel ⟨z,hz⟩
    exact (hG i z hzi).congr ((hAgree i).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzi)).symm
  · intro x hx
    let i : U := ⟨x,hx⟩
    have hxi : embedReal x ∈ Metric.ball (embedReal i.val) (r i) := Metric.mem_ball_self (hr i)
    exact (hAgree i hxi).trans (hReal i x hxi)


/-- Agreement on an open real slice determines the genuine holomorphic germ
at every point of that slice. -/
theorem complex_extension_germ_unique {d : ℕ} {U : Set (Eucl d)}
    (hU : IsOpen U) {V W : Set (ComplexCoords d)} (hV : IsOpen V) (hW : IsOpen W)
    (hVsub : embedReal '' U ⊆ V) (hWsub : embedReal '' U ⊆ W)
    {F G : ComplexCoords d → ℂ} (hF : AnalyticOnNhd ℂ F V) (hG : AnalyticOnNhd ℂ G W)
    (he : ∀ x ∈ U, F (embedReal x) = G (embedReal x)) {x : Eucl d} (hx : x∈U) :
    F =ᶠ[𝓝 (embedReal x)] G := by
  have hX : embedReal x ∈ V∩W :=
    ⟨hVsub ⟨x,hx,rfl⟩,hWsub ⟨x,hx,rfl⟩⟩
  obtain ⟨r,hr,hVr⟩ := Metric.isOpen_iff.mp (hV.inter hW) (embedReal x) hX
  obtain ⟨ε,hε,hUε⟩ := Metric.isOpen_iff.mp hU x hx
  let δ := min r (ε/((d:ℝ)+1))
  have hδ : 0 < δ := lt_min hr (by positivity)
  let B := Metric.ball (embedReal x) δ
  have hB : B ⊆ V∩W := (Metric.ball_subset_ball (min_le_left _ _)).trans hVr
  have hreal (v : Eucl d) (hv : embedReal v ∈ B) : v∈U := by
    apply hUε
    rw [Metric.mem_ball,dist_eq_norm] at hv ⊢
    calc
      _ ≤ ((d:ℝ)+1)*‖embedReal (v-x)‖ := norm_embedReal_lower _
      _ < ((d:ℝ)+1)*δ := by rw [embedReal_sub]; gcongr
      _ ≤ _ := by
        rw [mul_comm]
        exact (le_div_iff₀ (show 0 < (d:ℝ)+1 by positivity)).mp (min_le_right _ _)
  have hEq := complex_polydisc_real_overlap hδ hδ
    (hF.mono (hB.trans inter_subset_left)) (hG.mono (hB.trans inter_subset_right))
    (fun v hv _ => he v (hreal v hv))
  exact hEq.eventuallyEq_of_mem ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
    (⟨Metric.mem_ball_self hδ,Metric.mem_ball_self hδ⟩))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.ComplexGerms
