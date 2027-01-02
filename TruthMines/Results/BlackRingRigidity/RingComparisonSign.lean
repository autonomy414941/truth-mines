/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingRegularMargins
public import TruthMines.Results.BlackRingRigidity.RingPolynomialProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform negative turning margin on the moving null-stationary
cone, using the denominator-free moving tangent projection. -/

@[expose] public noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace TruthMines.Results.BlackRingRigidity.RingComparison
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.Toroidal
open TruthMines.Results.MyersPerryRigidity.Comparison (Data Jet state jet mat uniform)

variable {ν : ℝ}

def dividedReference (ν : ℝ) (x X : E) :=
  turningCoefficient ν x*(polynomialStationary ν (state (reference ν) x X) 0)^2+
    shapeCoefficient ν x*projectedForm ν (state (reference ν) x X)

theorem dividedReference_eq (hν : 0<ν) (hν1 : ν<1) {x X : E}
    (hx : x∈levelDomain ν) :
    projectedHess ν (state (reference ν) x X)=(rho ν x-1)*dividedReference ν x X := by
  have hm : mat (state (reference ν) x X) = reference ν x := by ext a b; rfl
  rw [projectedHess_state]
  exact turning_all hν hν1 hx
    (polynomialStationary_tangent hν (p := state (reference ν) x X) hx.1)
    (by simpa [hm] using polynomialStationary_stationary ν (state (reference ν) x X))

theorem dividedReference_negative (hν : 0<ν) (hν1 : ν<1) {x X : E}
    (hx : x∈levelDomain ν) (hr : 1≤rho ν x) (hX : X≠0)
    (hN : levelPair ν x X=0) (hQ : form (reference ν x) X X=0)
    (hT : form (reference ν x) (e 0) X=0) (hT₀ : 0≤reference ν x 0 0) :
    dividedReference ν x X<0 := by
  have hx0 : X 0≠0 := by
    intro hz
    exact ((reference_stationaryVacuum hν hν1).spatial x hx.1 X hz hX).ne' hQ
  have hs := referenceProjection_ne hν hν1 (X:=X) hx
  have hm : mat (state (reference ν) x X) = reference ν x := by ext a b; rfl
  have hp := polynomialStationary_scale ν (state (reference ν) x X) hN (by rw [hm]; exact hT)
  have hP : polynomialStationary ν (state (reference ν) x X) 0≠0 := by
    rw [hp]
    exact mul_ne_zero hs hx0
  have hF : projectedForm ν (state (reference ν) x X)=0 := by
    unfold projectedForm
    rw [hm, hp]
    unfold form at hQ ⊢
    have he : (∑ i,∑ j,reference ν x i j*
        (projectionScale ν (state (reference ν) x X)*X i)*
        (projectionScale ν (state (reference ν) x X)*X j))=
        (projectionScale ν (state (reference ν) x X))^2*(∑ i,∑ j,reference ν x i j*X i*X j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _=>?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _=>?_
      ring
    change (∑ i,∑ j,reference ν x i j*
        (projectionScale ν (state (reference ν) x X)*X i)*
        (projectionScale ν (state (reference ν) x X)*X j))=0
    rw [he, hQ, mul_zero]
  unfold dividedReference
  rw [hF,mul_zero,add_zero]
  exact mul_neg_of_neg_of_pos (turningCoefficient_negative hν hν1 hx hr hT₀)
    (sq_pos_of_ne_zero hP)

private abbrev Box := (E × E) × (Jet × ℝ)
private def signRegion (ν : ℝ) : Set Box := {p | p.1.1∈levelDomain ν}
private def perturbed (ν : ℝ) (p : Box) : Matrix I I ℝ :=
  reference ν p.1.1+of p.2.1.1

private theorem open_signRegion (ν : ℝ) : IsOpen (signRegion ν) :=
  (levelDomain_open ν).preimage continuous_fst.fst

private theorem smooth_x {ν : ℝ} {f : E→ℝ} (hf : ContDiffOn ℝ ∞ f (levelDomain ν)) :
    ContDiffOn ℝ ∞ (fun p : Box=>f p.1.1) (signRegion ν) :=
  hf.comp contDiff_fst.fst.contDiffOn (fun _ hp=>hp)

private theorem smooth_perturbed (hν : 0<ν) (hν1 : ν<1) (i j : I) :
    ContDiffOn ℝ ∞ (fun p : Box=>perturbed ν p i j) (signRegion ν) :=
  (smooth_x ((contDiffOn_reference hν hν1 i j).mono diff_subset)).add
    (by simp only [of_apply]; fun_prop)

private theorem smooth_divided (hν : 0<ν) (hν1 : ν<1) :
    ContDiffOn ℝ ∞ (fun p : Box=>dividedReference ν p.1.1 p.1.2) (signRegion ν) := by
  have h₀ := reference_stationaryVacuum hν hν1
  have hx : ContDiffOn ℝ ∞ (fun p : Box=>p.1.1) (signRegion ν) :=
    contDiff_fst.fst.contDiffOn
  have hX : ContDiffOn ℝ ∞ (fun p : Box=>p.1.2) (signRegion ν) :=
    contDiff_fst.snd.contDiffOn
  have hp : ContDiffOn ℝ ∞ (fun p : Box=>state (reference ν) p.1.1 p.1.2) (signRegion ν) :=
    (hx.prodMk hX).prodMk ((cd_jet h₀).comp hx (fun _ h=>h.1))
  have hm : MapsTo (fun p : Box=>state (reference ν) p.1.1 p.1.2) (signRegion ν) (good ν) :=
    fun _ h=>⟨h.1,(reference_det_neg hν hν1 h.1).ne⟩
  have hP := (cd_projection hν).comp hp hm
  have hF := (cd_projectedForm hν).comp hp hm
  unfold dividedReference
  exact ((smooth_x (turningCoefficient_cd hν hν1)).mul ((contDiffOn_pi.mp hP 0).pow 2)).add
    ((smooth_x (shapeCoefficient_cd hν hν1)).mul hF)

private def admissible (ν : ℝ) (p : Box) : Prop :=
  ‖p.1.2‖=1→levelPair ν p.1.1 p.1.2=0→
  form (perturbed ν p) p.1.2 p.1.2=0→form (perturbed ν p) (e 0) p.1.2=0→
  0≤perturbed ν p 0 0→dividedReference ν p.1.1 p.1.2 < -p.2.2

private theorem margin_at (hν : 0<ν) (hν1 : ν<1) (z : E×E) (hz : z∈shell ν (outerCut ν)) :
    ∀ᶠ p : Box in 𝓝 (z,0), admissible ν p := by
  let p : Box := (z,0)
  have hL : z.1∈levelDomain ν := shell_levelDomain hν (cut_bounds hν hν1).2.2 (z := z) hz
  have ho : signRegion ν∈𝓝 p := (open_signRegion ν).mem_nhds hL
  have hn : ContDiffOn ℝ ∞ (fun q : Box=>levelPair ν q.1.1 q.1.2) (signRegion ν) :=
    ContDiffOn.sum fun i _=>(smooth_x ((rhoCov_smooth hν i).mono diff_subset)).mul (by fun_prop)
  have hq : ContDiffOn ℝ ∞ (fun q : Box=>form (perturbed ν q) q.1.2 q.1.2) (signRegion ν) := by
    unfold form
    exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
      ((smooth_perturbed hν hν1 i j).mul (by fun_prop)).mul (by fun_prop)
  have ht : ContDiffOn ℝ ∞ (fun q : Box=>form (perturbed ν q) (e 0) q.1.2) (signRegion ν) := by
    unfold form
    exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
      ((smooth_perturbed hν hν1 i j).mul contDiffOn_const).mul (by fun_prop)
  have hm : perturbed ν p=reference ν z.1 := by
    ext i j
    simp [perturbed,p]
  by_cases hu : ‖p.1.2‖=1
  · by_cases hv : levelPair ν p.1.1 p.1.2=0
    · by_cases hw : form (perturbed ν p) p.1.2 p.1.2=0
      · by_cases he : form (perturbed ν p) (e 0) p.1.2=0
        · rcases le_or_gt 0 (perturbed ν p 0 0) with htime|htime
          · rw [hm] at hw he htime
            have hX : p.1.2≠0 := by intro h; simp [h] at hu
            have hneg := dividedReference_negative hν hν1 hL hz.1.2.1 hX hv hw he htime
            have h0 : dividedReference ν p.1.1 p.1.2 < -p.2.2 := by simpa [p] using hneg
            have hc : ContinuousAt (fun q : Box=> -q.2.2) p := by fun_prop
            filter_upwards [((smooth_divided hν hν1).continuousOn.continuousAt ho).eventually_lt hc h0]
              with q h
            exact fun _ _ _ _ _=>h
          · filter_upwards [((smooth_perturbed hν hν1 0 0).continuousOn.continuousAt ho).eventually_lt
              continuousAt_const htime] with q h
            exact fun _ _ _ _ h'=>False.elim (not_lt_of_ge h' h)
        · filter_upwards [(ht.continuousOn.continuousAt ho).eventually_ne he] with q h
          exact fun _ _ _ h' _=>(h h').elim
      · filter_upwards [(hq.continuousOn.continuousAt ho).eventually_ne hw] with q h
        exact fun _ _ h' _ _=>(h h').elim
    · filter_upwards [(hn.continuousOn.continuousAt ho).eventually_ne hv] with q h
      exact fun _ h' _ _ _=>(h h').elim
  · have hc : ContinuousAt (fun q : Box=>‖q.1.2‖) p := by fun_prop
    filter_upwards [hc.eventually_ne hu] with q h
    exact fun h' _ _ _ _=>(h h').elim

private theorem common_margin (hν : 0<ν) (hν1 : ν<1) :
    ∃ δ : ℝ,0<δ ∧ ∀ g U,StationaryVacuum ν g U→Close ν g (reference ν) δ→
      ∀ x X,(x,X)∈shell ν (outerCut ν)→‖X‖=1→levelPair ν x X=0→
      form (g x) X X=0→form (g x) (e 0) X=0→0≤g x 0 0→dividedReference ν x X < -δ := by
  obtain ⟨h₁,h₂,h₃⟩ := cut_bounds hν hν1
  obtain ⟨d,hd,hD⟩ := uniform (compact_shell hν (zero_lt_one.trans (h₁.trans_le h₂)).le h₃)
    (fun z u=>admissible ν (z,u)) (margin_at hν hν1)
  refine ⟨d/2,half_pos hd,fun g U h hc x X hx hX ht hq he htime=>?_⟩
  let u := jet g x-jet (reference ν) x
  have hu : ‖u‖<d := (close_jet h (reference_stationaryVacuum hν hν1) (half_pos hd)
      hc hx.1.2.1 hx.1.2.2).trans (half_lt_self hd)
  have hh : ‖(u,d/2)‖<d := by
    rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_of_pos (half_pos hd)]
    exact ⟨hu,half_lt_self hd⟩
  have hm : perturbed ν ((x,X),u,d/2)=g x := by
    ext i j
    simp [u,perturbed,jet]
  have hsign := hD _ hx _ hh hX ht
  rw [hm] at hsign
  exact hsign hq he htime

def HorizonFlat (ν : ℝ) (g : MetricField) : Prop :=
  ∀ x X,rho ν x=1→levelPair ν x X=0→form (scalarHessian g (rho ν) x) X X=0

theorem compact_sign (hν : 0<ν) (hν1 : ν<1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g U, StationaryVacuum ν g U → Close ν g (reference ν) ε →
      HorizonFlat ν g → ∀ x X, (x,X)∈shell ν (outerCut ν) → 1 < rho ν x → ‖X‖=1 →
      levelPair ν x X=0 → form (g x) X X=0 → form (g x) (e 0) X=0 → 0 ≤ g x 0 0 →
      form (scalarHessian g (rho ν) x) X X < 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := cut_bounds hν hν1
  obtain ⟨δ,hδ,hD⟩ := common_margin hν hν1
  have h₀ := reference_stationaryVacuum hν hν1
  obtain ⟨a,ha,hA⟩ := factored_error hν h₁ h₂ h₃ le_rfl le_rfl h₀
    (cd_projectedHess hν) (half_pos hδ)
  refine ⟨min δ a,lt_min hδ ha,fun g U h hc hf x X hx hr hX ht hq he htime=>?_⟩
  have hL : x∈levelDomain ν := shell_levelDomain hν h₃ (z := (x, X)) hx
  let y := bandTransport ν 1 x
  have hy : rho ν y=1 := bandTransport_level hν ⟨zero_lt_one,by simpa using hν1⟩ x
    ((levelDomain_iff hν x).mp hL)
  have hyL : y∈levelDomain ν := (levelDomain_iff hν y).mpr (by rw [hy]; exact ⟨zero_lt_one,by simpa using hν1⟩)
  have hs : projectedHess ν (state g y X)=projectedHess ν (state (reference ν) y X) := by
    rw [projectedHess_state (g:=g),
      hf _ _ hy (polynomialStationary_tangent hν (p := state g y X) hyL.1),
      dividedReference_eq hν hν1 hyL,hy,sub_self,zero_mul]
  have hsmall := hA g U h (close_mono (min_le_right _ _) hc) x X hx hr hs
  have hsign := hD g U h (close_mono (min_le_left _ _) hc) x X hx hX ht hq he htime
  rw [dividedReference_eq hν hν1 hL,projectedHess_scale ν g x X ht he] at hsmall
  have hneg := mul_lt_mul_of_pos_left hsign (sub_pos.mpr hr)
  have hp : (projectionScale ν (state g x X))^2*form (scalarHessian g (rho ν) x) X X<0 := by
    linarith [(abs_lt.mp hsmall).2,hneg,mul_pos (sub_pos.mpr hr) (half_pos hδ)]
  exact neg_of_mul_neg_right hp (sq_nonneg _)

end TruthMines.Results.BlackRingRigidity.RingComparison
