module
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.LocalTransportGerm
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SmoothJetTopology

/-! # Local smooth Cauchy evolution on a common neighborhood of arbitrary local data

A fixed cutoff on a compact subset of the original initial slice gives an actual
finite-jet neighborhood, not just a sequence of individual existence intervals.
Its physical Sobolev energy, and physical L² distance for pairs, are controlled
by local data seminorms. Uniform time displacement on the base ball then places
all solutions in the same open phase chart. The resulting map solves the actual
equation, is unique against arbitrary smooth competing germs, and is continuous
in every mixed spacetime Fréchet derivative on this common domain.

Classical context: T. Kato, *The Cauchy problem for quasi-linear symmetric
hyperbolic systems* (1975). We give the smooth three-space-dimensional case
with identity time matrix, not a claim of sharp rough-data regularity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Function Finset Set MeasureTheory
open scoped ContDiff Topology NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace LocalCone
local notation "X" => EuclideanSpace ℝ (Fin 3)
variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι
local notation "volX" => (volume : Measure X)
/-- One spatial cutoff and one compact controlling set, both independent of the
smooth perturbed datum. -/
structure DataWindow (Ω : Set X) (p : X) where
  inner : Set X
  carrier : Set X
  cut : X → ℝ
  isOpen_inner : IsOpen inner
  center : p ∈ inner
  isCompact_carrier : IsCompact carrier
  inner_subset : inner ⊆ carrier
  subset_domain : carrier ⊆ Ω
  smooth : ContDiff ℝ ∞ cut
  one_on : ∀ x ∈ inner,cut x = 1
  zero_off : ∀ x ∉ carrier,cut x = 0

theorem dataWindow_exists {Ω : Set X} {p : X} (ho : IsOpen Ω) (hp : p ∈ Ω) :
    Nonempty (DataWindow Ω p) := by
  obtain ⟨O,K,χ,oO,po,_,ck,kΩ,sχ,one,off,_⟩ :=
    localize_constrained_coefficient ho hp (f:=fun _ => (1:ℝ)) contDiffOn_const
      (⊤ : Submodule ℝ ℝ) 0 (by simp) (by simp)
  refine ⟨⟨O,K,χ,oO,po,ck,?_,kΩ,sχ,one,off⟩⟩
  intro x hx
  by_contra hk
  have h : (1:ℝ)=0 := (one hx).symm.trans (off x hk)
  norm_num at h

namespace DataWindow
variable {Ω : Set X} {p : X} (w : DataWindow Ω p)

def extend {H : Type*} [SMul ℝ H] (f : X → H) : X → H := fun x => w.cut x • f x

theorem extend_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : X → H) (x : X) (hx : x ∉ w.carrier) : w.extend f x = 0 := by
  simp [extend,w.zero_off x hx]

theorem extend_regular {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ho : IsOpen Ω) {f : X → H} (sf : ContDiffOn ℝ ∞ f Ω) :
    ContDiff ℝ ∞ (w.extend f) ∧ HasCompactSupport (w.extend f) := by
  refine ⟨contDiff_iff_contDiffAt.2 (fun x => ?_),
          HasCompactSupport.intro w.isCompact_carrier (fun x hx=>w.extend_zero f x hx)⟩
  by_cases hx : x ∈ w.carrier
  · exact w.smooth.contDiffAt.smul (sf.contDiffAt (ho.mem_nhds (w.subset_domain hx)))
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [w.isCompact_carrier.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact w.extend_zero f y hy

private theorem compact_jet_bounds {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ho : IsOpen Ω) {f : X → H} (sf : ContDiffOn ℝ ∞ f Ω) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k, ∀ x ∈ w.carrier, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
  classical
  have cc (j : ℕ) : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j f x‖) w.carrier := by
    apply ContinuousOn.norm
    intro x hx
    exact ((sf.contDiffAt (ho.mem_nhds (w.subset_domain hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast (show (j:ℕ∞ω) ≤ ∞ by simp))).continuousWithinAt
  choose M m using (fun j : Fin (k+1) => w.isCompact_carrier.bddAbove_image (cc j))
  let C := ∑i:Fin (k+1),|M i|
  refine ⟨C,sum_nonneg (fun i _ => abs_nonneg _),fun j hj x hx => ?_⟩
  let i : Fin (k+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (m i ⟨x,hx,rfl⟩).trans ((le_abs_self _).trans (single_le_sum (s:=univ)
    (f:=fun i:Fin (k+1)=>|M i|) (fun i _=>abs_nonneg _) (mem_univ i)))

/-- A finite compact-open seminorm of the local data controls the complete
inhomogeneous physical Sobolev energy of its one fixed extension. -/
theorem frame_energy_bound (b : OrthonormalBasis (Fin 3) ℝ X) (ho : IsOpen Ω) (k : ℕ) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ B : ℝ,0 ≤ B → ∀ f : X → V,ContDiffOn ℝ ∞ f Ω →
      (∀ j ≤ k,∀ x ∈ w.carrier,‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      frameEnergy b (w.extend f) k ≤ C * B^2 := by
  classical
  obtain ⟨M,m0,mb⟩ := w.compact_jet_bounds ho w.smooth.contDiffOn k
  let c := fun j : ℕ => ∑ i ∈ range (j+1),(j.choose i:ℝ)*M
  have cn (j : ℕ) : 0 ≤ c j := sum_nonneg (fun i _=>mul_nonneg (by positivity) m0)
  let C := ∑ α:FrameIndex 3 k,(volX).real w.carrier * (c α.1.val)^2
  refine ⟨C,sum_nonneg (fun α _=>mul_nonneg measureReal_nonneg (sq_nonneg _)),fun B b0 f sf hb => ?_⟩
  obtain ⟨se,_⟩ := w.extend_regular ho sf
  have full (j : ℕ) (hj : j ≤ k) (x : X) (hx : x ∈ w.carrier) :
      ‖iteratedFDeriv ℝ j (w.extend f) x‖ ≤ c j * B := by
    have hΩ := w.subset_domain hx
    have h := norm_iteratedFDerivWithin_smul_le w.smooth.contDiffOn sf ho.uniqueDiffOn hΩ
      (n:=j) (by simp)
    simp only [iteratedFDerivWithin_of_isOpen _ ho hΩ] at h
    apply h.trans
    rw [show c j * B = ∑ i ∈ range (j+1),((j.choose i:ℝ)*M)*B by simp only [c,sum_mul]]
    apply sum_le_sum
    intro i hi
    have ij : i ≤ j := Nat.le_of_lt_succ (mem_range.1 hi)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mb i (ij.trans hj) x hx) (by positivity))
      (hb (j-i) ((Nat.sub_le _ _).trans hj) x hx) (norm_nonneg _) (mul_nonneg (by positivity) m0)
  have each (α : FrameIndex 3 k) :
      (∫x,‖frameJet b (w.extend f) x α.2‖^2 ∂volX) ≤ ((volX).real w.carrier * (c α.1.val)^2) * B^2 := by
    let j := α.1.val
    have jq : j ≤ k := Nat.le_of_lt_succ α.1.isLt
    have cont : Continuous (fun x=>‖frameJet b (w.extend f) x α.2‖^2) := by
      change Continuous (fun x=>‖iteratedFDeriv ℝ j (w.extend f) x (fun i=>b (α.2 i))‖^2)
      have cj : Continuous (iteratedFDeriv ℝ j (w.extend f)) := se.continuous_iteratedFDeriv (by simp)
      fun_prop
    have outside (x : X) (hx : x ∉ w.carrier) : ‖frameJet b (w.extend f) x α.2‖^2=0 := by
      have no : x ∉ tsupport (w.extend f) := by
        apply notMem_tsupport_iff_eventuallyEq.2
        filter_upwards [w.isCompact_carrier.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact w.extend_zero f y hy
      have z : iteratedFDeriv ℝ j (w.extend f) x = 0 :=
        not_not.mp (fun h => no (support_iteratedFDeriv_subset (𝕜:=ℝ) (f:=w.extend f) j h))
      change ‖iteratedFDeriv ℝ j (w.extend f) x _‖ ^ 2 = 0
      simp [z]
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero outside]
    calc
      _ ≤ ∫_x in w.carrier,(c j * B)^2 ∂volX := by
        apply setIntegral_mono_on (cont.continuousOn.integrableOn_compact w.isCompact_carrier)
          (continuousOn_const.integrableOn_compact w.isCompact_carrier) w.isCompact_carrier.measurableSet
        intro x hx
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        have applyB := (iteratedFDeriv ℝ j (w.extend f) x).le_opNorm (fun i=>b (α.2 i))
        simpa only [frameJet,b.norm_eq_one,prod_const_one,mul_one] using applyB.trans
          (by simpa using full j jq x hx : ‖iteratedFDeriv ℝ j (w.extend f) x‖ *
              (∏ i,‖b (α.2 i)‖) ≤ c j * B)
      _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_pow,mul_assoc]
  simpa only [frameEnergy,C,sum_mul] using sum_le_sum (s:=univ) (fun α _=>each α)


theorem jetClose_values {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set X} {r : ℕ} {ε : ℝ} {u v : X → H} (h : JetClose K r ε u v)
    {x : X} (hx : x ∈ K) : dist (u x) (v x) < ε := by
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.dist_map]
    using h 0 (by simp) x hx

/-- One finite-jet neighborhood embeds into one physical-energy ball before
any perturbed evolution or convergent sequence has been chosen. -/
theorem energy_neighborhood (b : OrthonormalBasis (Fin 3) ℝ X) (ho : IsOpen Ω)
    {u : X → V} (su : ContDiffOn ℝ ∞ u Ω) (k : ℕ) (r : ℝ) (r0 : 0 ≤ r) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ v : X → V, ContDiffOn ℝ ∞ v Ω → JetClose w.carrier k r u v →
      frameEnergy b (w.extend v) k ≤ D := by
  obtain ⟨C,c0,cb⟩ := w.frame_energy_bound (ι:=ι) b ho k
  obtain ⟨M,m0,mb⟩ := w.compact_jet_bounds ho su k
  refine ⟨C*(M+r)^2,mul_nonneg c0 (sq_nonneg _),fun v sv close =>
    cb (M+r) (add_nonneg m0 r0) v sv (fun j hj x hx => ?_)⟩
  have hd := (close j (mem_range.2 (Nat.lt_succ_of_le hj)) x hx).le
  rw [dist_comm] at hd
  exact (norm_le_norm_add_const_of_dist_le hd).trans (add_le_add (mb j hj x hx) le_rfl)

/-- The physical L² norm of a difference of extended inputs is controlled by
the C⁰ distance on the same compact controlling set. -/
theorem pivot_control (b : OrthonormalBasis (Fin 3) ℝ X) (ho : IsOpen Ω) :
    ∃ L : ℝ,0 ≤ L ∧ ∀ (u v : X → V) (U G : Lp V 2 volX),
      ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
      ⇑U =ᵐ[volX] w.extend u → ⇑G =ᵐ[volX] w.extend v →
      ∀ {ε : ℝ},0 ≤ ε → JetClose w.carrier 0 ε u v → dist U G ≤ L*ε := by
  obtain ⟨C,c0,cb⟩ := w.frame_energy_bound (ι:=ι) b ho 0
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,fun u v U G su sv rU rG ε ep h => ?_⟩
  let d := fun x => u x - v x
  have bd : frameEnergy b (w.extend d) 0 ≤ C*ε^2 := by
    apply cb ε ep d (su.sub sv)
    intro j hj x hx
    have j0 : j=0 := Nat.eq_zero_of_le_zero hj
    rw [j0,norm_iteratedFDeriv_zero]
    exact (jetClose_values h hx).le
  have raw : ‖U-G‖^2 = ∫x, ‖w.extend d x‖^2 ∂volX := by
    rw [←real_inner_self_eq_norm_sq (U-G),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub U G,rU,rG] with x s e f
    simp only [real_inner_self_eq_norm_sq,s,Pi.sub_apply,e,f,extend,d,smul_sub]
  have low := frame_word_energy_le b (w.extend d) (q:=0) (k:=0) le_rfl (fun i=>Fin.elim0 i)
  simp only [frameJet,iteratedFDeriv_zero_apply] at low
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ep)).1
  rw [raw,mul_pow,Real.sq_sqrt c0]
  exact low.trans bd

private theorem seq_upper_of_tail (a : ℕ → ℝ) {C : ℝ} (event : ∀ᶠ n in atTop,a n ≤ C) :
    ∃ B : ℝ, ∀ n, a n ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 event
  let S := ∑i ∈ range N,|a i|
  refine ⟨max C S,fun n=>?_⟩
  rcases lt_or_ge n N with h|h
  · exact ((le_abs_self _).trans (single_le_sum (s:=range N) (f:=fun i=>|a i|)
      (fun i _=>abs_nonneg _) (mem_range.2 h))).trans (le_max_right _ _)
  · exact (hN n h).trans (le_max_left _ _)

theorem energy_bounded_of_convergence (b : OrthonormalBasis (Fin 3) ℝ X) (ho : IsOpen Ω)
    {d : ℕ → X → V} {u : X → V} (sd : ∀ n,ContDiffOn ℝ ∞ (d n) Ω)
    (su : ContDiffOn ℝ ∞ u Ω) (conv : ConvergesSmoothlyOn Ω d u) (k : ℕ) :
    ∃ B : ℝ,∀ n,frameEnergy b (w.extend (d n)) k ≤ B := by
  obtain ⟨C,_,hb⟩ := w.energy_neighborhood b ho su k 1 (by norm_num)
  apply seq_upper_of_tail (C:=C)
  filter_upwards [conv.eventually_jetClose w.isCompact_carrier w.subset_domain k (by norm_num : (0:ℝ)<1)] with n hn
  exact hb _ (sd n) hn

private theorem jetClose_mono_radius {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set X} {k : ℕ} {r R : ℝ} {u v : X → H} (h : JetClose K k r u v)
    (le : r ≤ R) : JetClose K k R u v := fun j hj x hx=>(h j hj x hx).trans_le le

private theorem jetClose_add {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set X} {k : ℕ} {r s : ℝ} {u v z : X → H} (h : JetClose K k r u v)
    (h' : JetClose K k s v z) : JetClose K k (r+s) u z := by
  intro j hj x hx
  exact (dist_triangle _ (iteratedFDeriv ℝ j v x) _).trans_lt (add_lt_add (h j hj x hx) (h' j hj x hx))

/-- One cutoff and one admissible data selection for the entire local smooth
neighborhood. The selection is also defined outside it, so convergence at
every admitted datum allows arbitrary smooth approximating sequences. -/
theorem select_ball (b : OrthonormalBasis (Fin 3) ℝ X) (ho : IsOpen Ω)
    (u : X → V) (su : ContDiffOn ℝ ∞ u Ω) :
    ∃ D : ℝ,0 ≤ D ∧ ∃ select : (X → V) → SmoothCauchyBall (ι:=ι) b D,
    (∀ v : X → V,ContDiffOn ℝ ∞ v Ω → JetClose w.carrier 5 2 u v →
      (select v).val = w.extend v) ∧
    ∀ v : X → V,ContDiffOn ℝ ∞ v Ω → JetClose w.carrier 5 1 u v →
    ∀ d : ℕ → X → V,(∀ n,ContDiffOn ℝ ∞ (d n) Ω) → ConvergesSmoothlyOn Ω d v →
    (∀ k : ℕ,∃ B : ℝ,∀ n,frameEnergy b (select (d n)).val k ≤ B) ∧
    ∀ P : SmoothCauchyBall (ι:=ι) b D → Lp V 2 volX,
      (∀ a,⇑(P a) =ᵐ[volX] a.val) → Tendsto (fun n=>P (select (d n))) atTop (𝓝 (P (select v))) := by
  classical
  obtain ⟨D,d0,within⟩ := w.energy_neighborhood b ho su 5 2 (by norm_num)
  have self : JetClose w.carrier 5 2 u u := fun _ _ _ _=>by simp
  have reg := w.extend_regular ho su
  let fallback : SmoothCauchyBall (ι:=ι) b D := ⟨w.extend u,reg.1,reg.2,within u su self⟩
  have make (v:X→V) : ∃ a:SmoothCauchyBall (ι:=ι) b D,ContDiffOn ℝ ∞ v Ω →
      JetClose w.carrier 5 2 u v → a.val=w.extend v := by
    by_cases h : ContDiffOn ℝ ∞ v Ω ∧ JetClose w.carrier 5 2 u v
    · have r := w.extend_regular ho h.1
      exact ⟨⟨w.extend v,r.1,r.2,within v h.1 h.2⟩,fun _ _=>rfl⟩
    · exact ⟨fallback,fun sv close=>(h ⟨sv,close⟩).elim⟩
  choose select actual using make
  refine ⟨D,d0,select,actual,fun v sv close d sd conv => ?_⟩
  have eventual : ∀ᶠ n in atTop,(select (d n)).val=w.extend (d n) := by
    filter_upwards [conv.eventually_jetClose w.isCompact_carrier w.subset_domain 5 (by norm_num:(0:ℝ)<1)] with n hn
    exact actual _ (sd n) (by convert jetClose_add close hn using 1; norm_num)
  have atV := actual v sv (jetClose_mono_radius close (by norm_num))
  refine ⟨fun k=>?_,fun P rep=>?_⟩
  · obtain ⟨B,all⟩ := w.energy_bounded_of_convergence b ho sd sv conv k
    apply seq_upper_of_tail (C:=B)
    filter_upwards [eventual] with n hn
    rw [hn]; exact all n
  · obtain ⟨L,l0,control⟩:=w.pivot_control (ι:=ι) b ho
    apply Metric.tendsto_nhds.2
    intro η pos
    let e:=η/(L+1)
    have posL : 0<L+1 := by linarith
    have ep : 0<e := div_pos pos posL
    have last : L*e<η := calc
      _ < (L+1)*e := mul_lt_mul_of_pos_right (by linarith) ep
      _ = η := by dsimp only [e];field_simp
    filter_upwards [eventual,conv.eventually_jetClose w.isCompact_carrier w.subset_domain 0 ep] with n hn nc
    have a := control v (d n) (P (select v)) (P (select (d n))) sv (sd n)
      (atV ▸ rep (select v)) (hn ▸ rep (select (d n))) ep.le nc
    rw [dist_comm (P (select v)) (P (select (d n)))] at a
    exact a.trans_lt last

/-- A uniform speed bound turns control of one initial compact neighborhood
into one genuine open spacetime patch inside the *original* phase domain.
The patch and the tolerance are chosen before the perturbed field. -/
theorem common_graph_window (ho : IsOpen Ω) {u : X → V} (su : ContDiffOn ℝ ∞ u Ω)
    {Q : Set ((ℝ × X) × V)} (oq : IsOpen Q) (hq : (((0:ℝ),p),u p) ∈ Q)
    {δ : ℝ} (dp : 0 < δ) (C : ℝ) :
    ∃ ε : ℝ,0 < ε ∧ ε ≤ 1 ∧ ∃ N : Set (ℝ × X),IsOpen N ∧ ((0:ℝ),p) ∈ N ∧
      N ⊆ Ioo (-δ) δ ×ˢ w.inner ∧
      ∀ q ∈ N,∀ v z : V,dist v (u q.2)<ε → dist z v ≤ C*|q.1| → (q,z) ∈ Q := by
  let o : ℝ × X := (0,p)
  obtain ⟨R,rp,ball⟩ := Metric.mem_nhds_iff.1 (oq.mem_nhds hq)
  let r:=R/4
  have hp : 0<r := by dsimp only [r];linarith
  let H := (fun q : ℝ × X => u q.2) ⁻¹' Metric.ball (u p) r
  have hu : p ∈ Ω := w.subset_domain (w.inner_subset w.center)
  have ch : ContinuousAt (fun q : ℝ × X => u q.2) o :=
    (su.continuousOn.continuousAt (ho.mem_nhds hu)).comp continuous_snd.continuousAt
  have opre : o ∈ interior H := mem_interior_iff_mem_nhds.2 (ch (Metric.ball_mem_nhds _ hp))
  let small : Set (ℝ × X) := {q | C * |q.1| < r}
  have os : IsOpen small := isOpen_lt (continuous_const.mul continuous_fst.abs) continuous_const
  let N := ((Ioo (-δ) δ ×ˢ w.inner) ∩ Metric.ball o R) ∩ (interior H ∩ small)
  refine ⟨min 1 r,lt_min (by norm_num) hp,min_le_left _ _,N,
    ((isOpen_Ioo.prod w.isOpen_inner).inter Metric.isOpen_ball).inter (isOpen_interior.inter os),
    ⟨⟨⟨⟨neg_lt_zero.mpr dp,dp⟩,w.center⟩,Metric.mem_ball_self rp⟩,
     opre,by simpa [small,o] using hp⟩,fun _ h=>h.1.1,fun q h v z hv hz=>ball ?_⟩
  apply Metric.mem_ball.2
  rw [Prod.dist_eq]
  refine max_lt (Metric.mem_ball.1 h.1.2) ?_
  have h₁ : dist z v < r := hz.trans_lt h.2.2
  have h₂ : dist v (u q.2) < r := hv.trans_le (min_le_right _ _)
  have h₃ : dist (u q.2) (u p) < r := Metric.mem_ball.1 (interior_subset h.2.1 : q ∈ H)
  have d := dist_triangle z v (u p)
  have d' := dist_triangle v (u q.2) (u p)
  dsimp only [r] at h₁ h₂ h₃
  linarith

end DataWindow


/-- One constructed common-neighborhood Cauchy operator. The arbitrary-input
extension is smooth on its common domain; the prescribed datum and original
equation are guaranteed throughout the indicated finite-jet neighborhood. -/
structure SymmetricCauchyFamily (b : OrthonormalBasis (Fin 3) ℝ X)
    (A : Fin 3 → ((ℝ × X) × V) → V →L[ℝ] V) (g : ((ℝ × X) × V) → V)
    (W : Set ((ℝ × X) × V)) (Ω : Set X) (p : X) (u₀ : X → V) where
  K : Set X
  N : Set (ℝ × X)
  ε : ℝ
  S : (X → V) → (ℝ × X) → V
  compact : IsCompact K
  subset_domain : K ⊆ Ω
  center : p ∈ interior K
  positive : 0 < ε
  open_domain : IsOpen N
  origin : ((0:ℝ),p) ∈ N
  regular : ∀v,ContDiffOn ℝ ∞ (S v) N
  solve : ∀ v : X → V,ContDiffOn ℝ ∞ v Ω → JetClose K 5 ε u₀ v →
      (∀ q ∈ N,(q,S v q)∈W ∧ HasDerivAt (fun t=>S v (t,q.2))
        (physicalTransport b A g q.1 (fun y=>S v (q.1,y)) q.2) q.1) ∧
      (∀ x,((0:ℝ),x) ∈ N → x ∈ Ω ∧ S v (0,x)=v x) ∧
      (∀ (x₀:X),((0:ℝ),x₀)∈N →
        ∀ (N' : Set (ℝ × X)) (v' : (ℝ × X) → V),IsOpen N' → ((0:ℝ),x₀) ∈ N' →
        ContDiffOn ℝ ∞ v' N' → (∀ᶠ x in 𝓝 x₀,v' (0,x)=v x) →
        (∀ q ∈ N',HasDerivAt (fun t=>v' (t,q.2))
          (physicalTransport b A g q.1 (fun y=>v' (q.1,y)) q.2) q.1) →
        S v =ᶠ[𝓝 ((0:ℝ),x₀)] v') ∧
      ∀ d : ℕ → X → V,(∀ n,ContDiffOn ℝ ∞ (d n) Ω) → ConvergesSmoothlyOn Ω d v →
        ConvergesSmoothlyOn N (fun n=>S (d n)) (S v)

/-- Smooth local well-posedness of the actual nonlinear symmetric transport
system in three space dimensions. The same open spacetime domain and solution
map serve every local smooth datum in one finite-jet neighborhood. Every full
mixed spacetime derivative converges for smoothly convergent data; competing
smooth solutions need no energy or support assumption and may be compared
at every initial-slice point of the common domain. -/
theorem smooth_local_symmetric_wellposed (b : OrthonormalBasis (Fin 3) ℝ X)
    (A : Fin 3 → ((ℝ × X) × V) → V →L[ℝ] V) (g : ((ℝ × X) × V) → V)
    (W : Set ((ℝ × X) × V)) (oW : IsOpen W) (sa : ∀ i,ContDiffOn ℝ ∞ (A i) W)
    (sg : ContDiffOn ℝ ∞ g W) (sym : ∀ q ∈ W,∀i,(A i q).toLinearMap.IsSymmetric)
    (Ω : Set X) (oΩ : IsOpen Ω) (p : X) (hp : p ∈ Ω)
    (u₀ : X → V) (s₀ : ContDiffOn ℝ ∞ u₀ Ω) (hg : (((0:ℝ),p),u₀ p) ∈ W) :
    Nonempty (SymmetricCauchyFamily b A g W Ω p u₀) := by
  classical
  let o : ℝ × X := (0,p)
  obtain ⟨w⟩ := dataWindow_exists oΩ hp
  obtain ⟨D,d0,select,admit,converge⟩ := w.select_ball b oΩ u₀ s₀
  obtain ⟨U,Q,B,G,oU,centerU,UW,cQ,_,sB,sG,same,off,sBsym⟩ :=
    localize_symmetric_transport oW hg A g sa sg sym
  obtain ⟨δ,_,dp,_,_,F,f,sol,_,dep,all⟩ := constructed_smooth_symmetric_system b (1:ℝ≥0) (by norm_num)
    D d0 B G (fun i=>A i (o,u₀ p)) Q cQ off sB sG (fun i y=>sBsym y i)
  obtain ⟨C,_,speed⟩ := common_time_displacement b D δ dp F f
    (fun a t h=>((sol a).2.1 t h).1.continuous) (fun a t h=>((sol a).2.1 t h).2)
    dep.base B G (fun i=>A i (o,u₀ p)) Q cQ off (fun i=>(sB i).of_le (by simp)) (sG.of_le (by simp))
    (fun a=>(sol a).2.2.2)
  obtain ⟨ε,ep,e1,N,oN,ip,inside,phase⟩ := w.common_graph_window oΩ s₀ oU centerU dp C
  let S := fun (v:X→V) (q:ℝ×X)=>f (select v) q.1 q.2
  have sub : N ⊆ Ioo (-δ) δ ×ˢ (univ:Set X) := fun q h=>⟨(inside h).1,mem_univ _⟩
  have inK : p ∈ interior w.carrier := mem_interior_iff_mem_nhds.2
    (mem_of_superset (w.isOpen_inner.mem_nhds w.center) w.inner_subset)
  have allRegular (v:X→V) : ContDiffOn ℝ ∞ (S v) N := (sol _).2.2.1.mono sub
  refine ⟨⟨w.carrier,N,ε,S,w.isCompact_carrier,w.subset_domain,inK,ep,oN,ip,allRegular,fun v sv close=>?_⟩⟩
  have near := DataWindow.jetClose_mono_radius close e1
  have admitted := admit v sv (DataWindow.jetClose_mono_radius near (by norm_num))
  have initial (x : X) (hx : x ∈ w.inner) : S v (0,x) = v x := by
    change f (select v) 0 x = _
    rw [(sol _).1,admitted]
    simp only [DataWindow.extend,w.one_on x hx,one_smul]
  have eqn (q : ℝ×X) (hq : q ∈ N) :
      (q,S v q) ∈ W ∧ HasDerivAt (fun t=>S v (t,q.2))
        (physicalTransport b A g q.1 (fun y=>S v (q.1,y)) q.2) q.1 := by
    have tim := (inside hq).1
    have space := (inside hq).2
    have h₁ : dist (v q.2) (u₀ q.2)<ε := by
      rw [dist_comm]; exact DataWindow.jetClose_values close (w.inner_subset space)
    have h₂ : dist (S v q) (v q.2) ≤ C*|q.1| := by
      rw [←initial q.2 space,dist_eq_norm]
      exact speed (select v) q.1 tim q.2
    have cp := phase q hq _ _ h₁ h₂
    obtain ⟨ab,gg⟩ := same _ cp
    refine ⟨UW cp,?_⟩
    have eqr : physicalTransport b B G q.1 (fun y=>S v (q.1,y)) q.2 =
        physicalTransport b A g q.1 (fun y=>S v (q.1,y)) q.2 := by
      simp only [physicalTransport,coefficientPhase,ab,gg]
    rw [←eqr]
    exact (sol (select v)).2.2.2 q.1 tim q.2
  refine ⟨eqn,(fun x h=>⟨w.subset_domain (w.inner_subset (inside h).2),initial x (inside h).2⟩),?_,?_⟩
  · intro x₀ xN N' v' oN' ip' sv' initial' equation'
    have xi : x₀∈w.inner := (inside xN).2
    have xΩ : x₀∈Ω := w.subset_domain (w.inner_subset xi)
    have center : (((0:ℝ),x₀),v x₀) ∈ W := by
      simpa only [initial x₀ xi] using (eqn (0,x₀) xN).1
    obtain ⟨_,_,_,_,_,_,_,unique⟩ :=
      smooth_local_symmetric_cauchy b A g W oW sa sg sym x₀ Ω oΩ xΩ v sv center
    have n : ∀ᶠ x in 𝓝 x₀, S v (0,x)=v x := by
      filter_upwards [w.isOpen_inner.mem_nhds xi] with x hx
      exact initial x hx
    exact (unique N (S v) oN xN (allRegular v) n (fun q h=>(eqn q h).2)).symm.trans
      (unique N' v' oN' ip' sv' initial' equation')
  · intro d sd h k
    obtain ⟨high,low⟩ := converge v sv near d sd h
    have zero : (0:ℝ) ∈ Icc (-δ) δ := ⟨neg_nonpos.mpr dp.le,dp.le⟩
    have rep (a : SmoothCauchyBall (ι:=ι) b D) : ⇑(F a 0) =ᵐ[volX] a.val := (sol a).1 ▸ ((sol a).2.1 0 zero).2
    exact (all (fun n=>select (d n)) (select v) (low (fun a=>F a 0) rep)
      (fun j=>high (5+j+1)) k).mono sub
end LocalCone
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
