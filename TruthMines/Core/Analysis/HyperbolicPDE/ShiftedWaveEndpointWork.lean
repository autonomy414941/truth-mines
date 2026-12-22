module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWaveStrongTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Signed work of an arbitrary weak material wave on the closed slab

This is an identity between the actual endpoint energies, including exceptional
times of the input Lebesgue class. It includes the full variable-coefficient
derivative and the actual force, with no state derivative on the right.
-/
set_option autoImplicit false
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- An actual mean approaches the strong trace even at an endpoint if the one-sided
windows stay in the slab. No point values of an L² representative are assumed. -/
private theorem mean_at_trace (z : GlobalL2 X) (W : C(ℝ,X)) {s t : ℝ}
    (zw : ⇑z =ᵐ[slab s t] ⇑W) {q : ℝ} (qm : q ∈ Icc s t)
    (h : ℕ → ℝ) (jt : Tendsto h atTop (𝓝[≠] 0)) (jw : ∀ n, q+h n ∈ Icc s t) :
    Tendsto (fun n => meanField z (h n) q) atTop (𝓝 (W q)) := by
  have E (n : ℕ) : meanField z (h n) q = (h n)⁻¹ • ∫ v in q..q+h n, W v := by
    apply congrArg ((h n)⁻¹ • ·)
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp zw,(volume : Measure ℝ).ae_ne s] with v hx hs mr
    have mem := (uIcc_subset_Icc qm (jw n)) (uIoc_subset_uIcc mr)
    exact hx ⟨lt_of_le_of_ne mem.1 hs.symm,mem.2⟩
  have d := intervalIntegral.integral_hasDerivAt_right (W.continuous.intervalIntegrable q q)
    W.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter (W.continuous.continuousAt (x:=q))
  have w : Tendsto (fun u : ℝ => u⁻¹ • ∫ v in q..q+u, W v) (𝓝[≠] 0) (𝓝 (W q)) := by
    simpa only [intervalIntegral.integral_same,sub_zero] using d.tendsto_slope_zero
  simpa only [funext E,Function.comp_def] using w.comp jt

omit [CompleteSpace X] in
private theorem integrable_op_pair (D : ℝ → X →L[ℝ] X) (K : ℝ≥0)
    (md : AEStronglyMeasurable D) (bd : ∀ᵐ r : ℝ, ‖D r‖ ≤ (K:ℝ)) (x y : GlobalL2 X) :
    Integrable (fun r : ℝ => inner ℝ (D r (x r)) (y r)) := by
  have ax : AEStronglyMeasurable (fun r => D r (x r)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (md.prodMk (Lp.memLp x).aestronglyMeasurable)
  have mx := MemLp.of_le_mul (c:=(K:ℝ)) (Lp.memLp x) ax (bd.mono (fun r hr =>
    ((D r).le_opNorm (x r)).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))))
  have eq := mx.coeFn_toLp
  refine (L2.integrable_inner (𝕜:=ℝ) (mx.toLp _) y).congr ?_
  filter_upwards [eq] with r hr; rw [hr]

omit [CompleteSpace X] in
private theorem signed_split (D : ℝ → X →L[ℝ] X) (K : ℝ≥0)
    (md : AEStronglyMeasurable D) (bd : ∀ᵐ r : ℝ, ‖D r‖ ≤ (K:ℝ))
    (x y : GlobalL2 X) (a b : ℝ) :
    (∫ r in a..b, 2*inner ℝ (y r) (x r)-inner ℝ (D r (x r)) (x r)) =
      2*(∫ r in a..b, inner ℝ (y r) (x r)) - ∫ r in a..b, inner ℝ (D r (x r)) (x r) := by
  rw [intervalIntegral.integral_sub ((L2.integrable_inner (𝕜:=ℝ) y x).const_mul (2:ℝ)).intervalIntegrable
    (integrable_op_pair D K md bd x x).intervalIntegrable,intervalIntegral.integral_const_mul]

/-- The signed work functional is continuous for independent L² state and load
sequences on every ordered interval, including the coefficient-work term. -/
private theorem signed_limit {ι : Type*} {l : Filter ι} (D : ℝ → X →L[ℝ] X) (K : ℝ≥0)
    (md : AEStronglyMeasurable D) (bd : ∀ᵐ r : ℝ, ‖D r‖ ≤ (K:ℝ)) {a b : ℝ} (ab : a≤b)
    {x y : GlobalL2 X} {u v : ι→GlobalL2 X} (ut : Tendsto u l (𝓝 x)) (vt : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => ∫ r in a..b, 2*inner ℝ (v i r) (u i r)-inner ℝ (D r (u i r)) (u i r)) l
      (𝓝 (∫ r in a..b, 2*inner ℝ (y r) (x r)-inner ℝ (D r (x r)) (x r))) := by
  have qb : ∀ᵐ r : ℝ, ‖(ContinuousLinearMap.id ℝ X)‖ ≤ ((1:ℝ≥0):ℝ) :=
    .of_forall fun _ => ContinuousLinearMap.norm_id_le
  have uv := interval_inner_tendsto (fun _ : ℝ => ContinuousLinearMap.id ℝ X) 1 aestronglyMeasurable_const qb ab vt ut
  have ud := interval_inner_tendsto D K md bd ab ut ut
  simp only [ContinuousLinearMap.id_apply] at uv
  simpa only [signed_split D K md bd] using ((tendsto_const_nhds (x:=(2:ℝ))).mul uv).sub ud

/-- Pass from positive or negative translated windows to the real boundary work law.
Only the endpoints use pointwise time continuity; all spacetime products use strong L². -/
private theorem window_work (R : X →L[ℝ] X) (B D : ℝ → X →L[ℝ] X)
    {s t : ℝ} (p₀ : X) (z f : GlobalL2 X)
    (eq : (fun r => R (B r (z r))) =ᵐ[slab s t] fun r => p₀ + ∫ v in s..r, z v+R (f v))
    (sk : ∀ x : X, inner ℝ x (R x)=0) (K : ℝ≥0) (lip : LipschitzWith K B)
    (md : AEStronglyMeasurable D) (db : ∀ᵐ r : ℝ, HasDerivAt B (D r) r)
    (bs : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (W : C(ℝ,X)) (zw : ⇑z =ᵐ[slab s t] ⇑W)
    {a b : ℝ} (ab : a≤b) (am : a∈Icc s t) (bm : b∈Icc s t)
    (h : ℕ→ℝ) (ht : Tendsto h atTop (𝓝[≠] 0)) (win : ∀ n, ∀ q ∈ Icc a b, q+h n ∈ Icc s t) :
    inner ℝ (B b (W b)) (W b)-inner ℝ (B a (W a)) (W a) =
      ∫ r in a..b, 2*inner ℝ (f r) (z r)-inner ℝ (D r (z r)) (z r) := by
  obtain ⟨e,et,de⟩ := material_steklov_derivative B D K lip md db z
  have bd : ∀ᵐ r : ℝ, ‖D r‖ ≤ (K:ℝ) := db.mono fun r hr => by
    rw [←hr.deriv]; exact norm_deriv_le_of_lipschitz lip
  have ez : e 0=0 := by
    apply Lp.ext
    filter_upwards [de 0,Lp.coeFn_zero X 2 (volume : Measure ℝ)] with r hr hz
    have dd : HasDerivAt (fun _ : ℝ => (0:X)) (e 0 r) r := by
      simpa only [meanField,inv_zero,zero_smul,map_zero,zero_add] using hr
    exact (dd.unique (hasDerivAt_const r (0:X))).trans hz.symm
  let zₙ := fun n => meanL2 z (h n)
  let fₙ := fun n => meanL2 f (h n)+e (h n)
  have zt : Tendsto zₙ atTop (𝓝 z) := (meanL2_tendsto z).comp ht
  have ft : Tendsto fₙ atTop (𝓝 f) := by
    simpa only [fₙ,Function.comp_def,add_zero] using ((meanL2_tendsto f).comp ht).add (et.comp ht)
  let A := fun n => meanField z (h n) a
  let Bn := fun n => meanField z (h n) b
  have at₁ : Tendsto A atTop (𝓝 (W a)) := mean_at_trace z W zw am h ht (fun n => win n a ⟨le_rfl,ab⟩)
  have at₂ : Tendsto Bn atTop (𝓝 (W b)) := mean_at_trace z W zw bm h ht (fun n => win n b ⟨ab,le_rfl⟩)
  have L : Tendsto (fun n => inner ℝ (B b (Bn n)) (Bn n) - inner ℝ (B a (A n)) (A n)) atTop
      (𝓝 (inner ℝ (B b (W b)) (W b) - inner ℝ (B a (W a)) (W a))) :=
    (((B b).continuous.continuousAt.tendsto.comp at₂).inner (𝕜:=ℝ) at₂).sub
      (((B a).continuous.continuousAt.tendsto.comp at₁).inner (𝕜:=ℝ) at₁)
  have I := signed_limit D K md bd ab zt ft
  apply tendsto_nhds_unique L (I.congr' (.of_forall fun n => ?_))
  have inc : uIcc a b ⊆ Icc s t := uIcc_subset_Icc am bm
  have val : ∀ᵐ q : ℝ, q∈uIcc a b → q∈Ioc s t ∧ q+h n∈Ioc s t ∧ q+0∈Ioc s t := by
    filter_upwards [(volume : Measure ℝ).ae_ne s,(volume : Measure ℝ).ae_ne (s-h n)] with q q0 qh m
    have m₁ := inc m
    have m₂ := win n q (by rwa [uIcc_of_le ab] at m)
    have m₃ : q∈Ioc s t := ⟨lt_of_le_of_ne m₁.1 q0.symm,m₁.2⟩
    exact ⟨m₃,⟨lt_of_le_of_ne m₂.1 (fun hq => qh (by linarith)),m₂.2⟩,by simpa using m₃⟩
  have E := difference_work R B D p₀ z f eq sk db e de (h n) 0 a b
    lip.lipschitzOnWith.absolutelyContinuousOnInterval (fun q qm => bs q (inc qm)) val
  have z0 : ∀ q : ℝ, meanField z 0 q=0 := fun q => by simp [meanField]
  have f0 : meanL2 f 0=0 := by simp [meanL2]
  simp only [z0,sub_zero,ez,f0,add_zero] at E
  change (∫ r in a..b, 2*inner ℝ (fₙ n r) (zₙ n r)-inner ℝ (D r (zₙ n r)) (zₙ n r)) =
    inner ℝ (B b (Bn n)) (Bn n)-inner ℝ (B a (A n)) (A n)
  rw [show inner ℝ (B b (Bn n)) (Bn n)-inner ℝ (B a (A n)) (A n) = _ from E]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [meanL2_ae z (h n)] with q qm _; rw [qm]

/-- Signed energy on the whole closed slab, for every strong time representative
of the original weak material solution. The initial or terminal point may be
exceptional for the input L² class, and no derivative of the state is assumed. -/
theorem signed_material_work (R : X →L[ℝ] X) (B D : ℝ → X →L[ℝ] X)
    {s t : ℝ} (st : s<t) (p₀ : X) (z f : GlobalL2 X)
    (eq : (fun r => R (B r (z r))) =ᵐ[slab s t] fun r => p₀ + ∫ v in s..r, z v+R (f v))
    (sk : ∀ x : X, inner ℝ x (R x)=0) (K : ℝ≥0) (lip : LipschitzWith K B)
    (md : AEStronglyMeasurable D) (db : ∀ᵐ r : ℝ, HasDerivAt B (D r) r)
    (bs : ∀ r ∈ Icc s t, ∀ x y, inner ℝ (B r x) y = inner ℝ (B r y) x)
    (W : C(ℝ,X)) (zw : ⇑z =ᵐ[slab s t] ⇑W) :
    ∀ a ∈ Icc s t, ∀ b ∈ Icc s t, inner ℝ (B b (W b)) (W b)-inner ℝ (B a (W a)) (W a) =
      ∫ r in a..b, 2*inner ℝ (f r) (W r)-inner ℝ (D r (W r)) (W r) := by
  let E := fun q : ℝ => inner ℝ (B q (W q)) (W q)
  let G := fun q : ℝ => 2*inner ℝ (f q) (z q)-inner ℝ (D q (z q)) (z q)
  have bd : ∀ᵐ r : ℝ, ‖D r‖ ≤ (K:ℝ) := db.mono fun r hr => by
    rw [←hr.deriv]; exact norm_deriv_le_of_lipschitz lip
  have ig : Integrable G := ((L2.integrable_inner (𝕜:=ℝ) f z).const_mul (2:ℝ)).sub
    (integrable_op_pair D K md bd z z)
  let m := (s+t)/2
  have sm : s<m := by dsimp [m]; linarith only [st]
  have mt : m<t := by dsimp [m]; linarith only [st]
  let L := (t-s)/2
  have Lp : 0<L := by dsimp [L]; linarith only [st]
  obtain ⟨j,jpos,jf,jb'⟩ := exists_signed_windows Lp
  have jp (n : ℕ) := (jpos n).1
  have jb (n : ℕ) := (jpos n).2
  have left (a : ℝ) (ha : a∈Icc s m) : E a-E s=∫ r in s..a, G r :=
    window_work R B D p₀ z f eq sk K lip md db bs W zw ha.1 ⟨le_rfl,st.le⟩
      ⟨ha.1,ha.2.trans mt.le⟩ j jf (by
        intro n q hq; obtain ⟨hq1,hq2⟩ := hq
        have h := jb n
        exact ⟨by linarith only [hq1,jp n],by dsimp [L] at h; dsimp [m] at ha; linarith only [hq2,ha.2,h]⟩)
  have right (a : ℝ) (ha : a∈Icc m t) : E a-E m=∫ r in m..a, G r :=
    window_work R B D p₀ z f eq sk K lip md db bs W zw ha.1 ⟨sm.le,mt.le⟩
      ⟨sm.le.trans ha.1,ha.2⟩ (fun n => -j n) jb' (by
        intro n q hq; obtain ⟨hq1,hq2⟩ := hq
        have h := jb n
        exact ⟨by dsimp [m] at hq1; dsimp [L] at h; linarith only [hq1,h],by linarith only [hq2,ha.2,jp n]⟩)
  have whole (a : ℝ) (ha : a∈Icc s t) : E a-E s=∫ r in s..a, G r := by
    by_cases am : a≤m
    · exact left a ⟨ha.1,am⟩
    · rw [←intervalIntegral.integral_add_adjacent_intervals ig.intervalIntegrable ig.intervalIntegrable (b:=m)]
      linarith only [left m ⟨sm.le,le_rfl⟩,right a ⟨(not_le.mp am).le,ha.2⟩]
  intro a am b bm
  calc
    _ = (E b-E s)-(E a-E s) := by dsimp [E]; ring
    _ = ∫ r in a..b, G r := by
      rw [whole a am,whole b bm,intervalIntegral.integral_interval_sub_left ig.intervalIntegrable ig.intervalIntegrable]
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp zw,(volume : Measure ℝ).ae_ne s] with q hx hs mr
      have mem := (uIcc_subset_Icc am bm) (uIoc_subset_uIcc mr)
      dsimp only [G]; rw [hx ⟨lt_of_le_of_ne mem.1 hs.symm,mem.2⟩]

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
