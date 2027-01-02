/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.ReferenceAsymptotic
public import TruthMines.Results.BlackRingRigidity.AxisExtension
public import TruthMines.Results.MyersPerryRigidity.GlobalAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Complete global periodic isometric action of a genuine stationary
Killing field extending a periodic open exterior collar of the balanced
ring. The far-region velocity estimate is from the actual uniform
Cartesian asymptotic flatness, not from the spherical Myers--Perry
radial coordinate. The two conserved Killing integrals, compact
confinement theorem and first-jet isometry uniqueness are reused. -/

@[expose] public noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology BigOperators
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.MyersPerryRigidity (coords translate StationaryKilling stationaryOn)
open TruthMines.Results.MyersPerryRigidity.Flow
namespace TruthMines.Results.BlackRingRigidity

/-- The exterior in the Euclidean model of the actual Killing equation. -/
def ringExterior (ν : ℝ) : Set Vec5 := coords ⁻¹' exterior ν

/-- The actual horizon-normalized level in the Euclidean model. -/
def ringLevel (ν : ℝ) (x : Vec5) : ℝ := rho ν (coords x)

/-- An entire open exterior collar of fixed positive level width. -/
def periodicSeedBand (ν δ : ℝ) : Set Vec5 :=
  {x | 1 < ringLevel ν x ∧ ringLevel ν x < 1+δ}

/-- A periodic seed of the same actual Killing field.
It gives complete integral curves only on its own invariant region. -/
structure PeriodicExteriorSeed (ν : ℝ) (Z : VecField5) where
  region : Set Vec5
  open_region : IsOpen region
  inside : region ⊆ ringExterior ν
  covers : ∃ δ : ℝ, 0 < δ ∧ periodicSeedBand ν δ ⊆ region
  flow : ℝ → Vec5 → Vec5
  flow_zero : ∀ x ∈ region, flow 0 x=x
  invariant : ∀ t, MapsTo (flow t) region region
  generates : ∀ x ∈ region, ∀ t, HasDerivAt (fun s => flow s x) (Z (flow t x)) t
  kernel : ∀ t : ℝ, (∀ x ∈ region, flow t x=x) ↔ ∃ n : ℤ, t=n

private theorem ringLevel_continuous {ν : ℝ} (hν : 0 < ν) : Continuous (ringLevel ν) :=
  (continuous_rho hν).comp coords.continuous

private theorem open_ringExterior {ν : ℝ} (hν : 0 < ν) : IsOpen (ringExterior ν) :=
  (open_exterior hν).preimage coords.continuous

private theorem ringLevel_translate (ν t : ℝ) (x : Vec5) :
    ringLevel ν (translate t x)=ringLevel ν x := by
  unfold ringLevel
  rw [show coords (translate t x)=shift t (coords x) from MyersPerryRigidity.coords_translate t x,
    rho_shift]

private theorem exterior_translate {ν : ℝ} (t : ℝ) : MapsTo (translate t) (ringExterior ν) (ringExterior ν) := by
  intro x hx
  change 1 < ringLevel ν (translate t x)
  rwa [ringLevel_translate]

private theorem ringPatch {ν : ℝ} (hν : 0 < ν) {g : MetricField} {U : Set E}
    (h : StationaryVacuum ν g U) : MyersPerryRigidity.Multiplier.Patch (g ∘ coords) (ringExterior ν) := by
  have hU : ringExterior ν ⊆ coords ⁻¹' U := fun x hx => h.covers _ (show 1 < rho ν (coords x) from hx).le
  exact ⟨open_ringExterior hν, fun i j => (h.smooth i j).comp coords.contDiff.contDiffOn hU,
    fun _ hx => h.symmetric _ (hU hx), fun _ hx => (h.determinant _ (hU hx)).ne⟩

private theorem ringSystem {ν : ℝ} (hν : 0 < ν) {m : Sym2Field5} {Z : VecField5}
    (hz : StationaryKilling m (ringExterior ν) Z) : System Z (ringExterior ν) :=
  ⟨open_ringExterior hν,hz.smooth⟩

private theorem seedOrbit {ν : ℝ} {Z : VecField5} (P : PeriodicExteriorSeed ν Z)
    {x : Vec5} (hx : x ∈ P.region) :
    solution Z (ringExterior ν) (fun t => P.flow t x) univ :=
  fun t _ => ⟨P.generates x hx t, P.inside (P.invariant t hx)⟩

private theorem outsideSeed {ν : ℝ} (hν : 0 < ν) {m : Sym2Field5} {Z : VecField5}
    (hz : StationaryKilling m (ringExterior ν) Z) (P : PeriodicExteriorSeed ν Z)
    {f : ℝ → Vec5} {r t : ℝ} (hx : f 0 ∉ P.region)
    (hf : solution Z (ringExterior ν) f (Ioo (-r) r)) (ht : t ∈ Ioo (-r) r) :
    f t ∉ P.region := by
  intro hi
  let y := fun s => P.flow (s-t) (f t)
  have hy : solution Z (ringExterior ν) y (Ioo (-r) r) := by
    intro s _
    obtain ⟨hd,hm⟩ := seedOrbit P hi (s-t) (mem_univ _)
    have h' := hd.scomp s ((hasDerivAt_id' s).sub_const t)
    rw [one_smul] at h'
    exact ⟨h',hm⟩
  have h₀ : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
  have hq := (ringSystem hν hz).unique ht hf hy
    (by simp only [y,sub_self,P.flow_zero _ hi]) h₀
  exact hx (hq.symm ▸ show y 0 ∈ P.region from P.invariant _ hi)

private theorem lowerLevel {ν : ℝ} (hν : 0 < ν) {m : Sym2Field5} {Z : VecField5}
    (hz : StationaryKilling m (ringExterior ν) Z) (P : PeriodicExteriorSeed ν Z)
    {δ : ℝ} (hi : periodicSeedBand ν δ ⊆ P.region) {f : ℝ → Vec5} {r t : ℝ}
    (hx : f 0 ∉ P.region) (hf : solution Z (ringExterior ν) f (Ioo (-r) r))
    (ht : t ∈ Ioo (-r) r) : 1+δ ≤ ringLevel ν (f t) :=
  le_of_not_gt (fun h => outsideSeed hν hz P hx hf ht (hi ⟨(hf _ ht).2,h⟩))

private theorem spatialSize_translate (t : ℝ) (x : Vec5) :
    spatialSize (coords (translate t x))=spatialSize (coords x) := by
  rw [show coords (translate t x)=shift t (coords x) from MyersPerryRigidity.coords_translate t x]
  simp [spatialSize]

private theorem compactSpatialSection {ν δ R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) :
    IsCompact {x : Vec5 | x 0=0 ∧ spatialSize (coords x) ≤ R ∧ 1+δ ≤ ringLevel ν x} := by
  let K := {x : Vec5 | x 0=0 ∧ spatialSize (coords x) ≤ R ∧ 1+δ ≤ ringLevel ν x}
  have hs : Continuous (fun x : Vec5 => spatialSize (coords x)) := by unfold spatialSize u1 u2; fun_prop
  have hc : IsClosed K := (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_le hs continuous_const).inter (isClosed_le continuous_const (ringLevel_continuous hν)))
  refine (isCompact_closedBall (0:Vec5) (Real.sqrt R)).of_isClosed_subset hc ?_
  intro x hx
  have hnorm : ‖x‖^2=spatialSize (coords x) := by
    rw [MyersPerryRigidity.Far.norm_sq, Fin.sum_univ_five]
    have ht : coords x 0=0 := hx.1
    simp [spatialSize,u1,u2,ht]
    ring
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hR,hnorm]
  exact hx.2.1

private theorem bound_on_spatial_section {ν δ R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (hδ : 0 < δ)
    {m : Sym2Field5} {Z : VecField5} (hz : StationaryKilling m (ringExterior ν) Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 1+δ ≤ ringLevel ν y → spatialSize (coords y) ≤ R → ‖Z y‖ ≤ C := by
  let K := {x : Vec5 | x 0=0 ∧ spatialSize (coords x) ≤ R ∧ 1+δ ≤ ringLevel ν x}
  have hk : IsCompact K := compactSpatialSection hν hR
  have hi : K ⊆ ringExterior ν := fun _ hx => (lt_add_of_pos_right _ hδ).trans_le hx.2.2
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hz.smooth.continuousOn.mono hi)
  refine ⟨|C|,abs_nonneg _,fun y h₁ h₂ => ?_⟩
  have hy : y ∈ ringExterior ν := (lt_add_of_pos_right _ hδ).trans_le h₁
  let z := MyersPerryRigidity.Radial.zeroTime y
  have hzK : z ∈ K := by
    refine ⟨MyersPerryRigidity.Radial.time_zero y, ?_,?_⟩
    · change spatialSize (coords (translate (-(y 0)) y)) ≤ R
      rwa [spatialSize_translate]
    · change 1+δ ≤ ringLevel ν (translate (-(y 0)) y)
      rwa [ringLevel_translate]
  have hh := hC z hzK
  change ‖Z (translate (-(y 0)) y)‖ ≤ C at hh
  rw [hz.stationary _ hy] at hh
  exact hh.trans (le_abs_self _)

-- On the truly asymptotic region, the mixed terms cancel by symmetry
-- in the energy combination used by the two existing first integrals.

private def spatialPart (u : E) : E := fun i => if i=0 then 0 else u i

private theorem energy_split {M : Matrix I I ℝ} (hsym : M.IsSymm) (u : E) :
    MyersPerryRigidity.Far.energy M u =
      -M 0 0*(u 0)^2+form M (spatialPart u) (spatialPart u) := by
  have h1 := hsym.apply 0 1
  have h2 := hsym.apply 0 2
  have h3 := hsym.apply 0 3
  have h4 := hsym.apply 0 4
  simp [MyersPerryRigidity.Far.energy, MyersPerryRigidity.form, MyersPerryRigidity.e,
    form,spatialPart,Fin.sum_univ_five,Pi.single_apply,h1,h2,h3,h4]
  ring

private theorem pair_error {a b d : ℝ} (hd : |d| ≤ 1/40) :
    -(1/80:ℝ)*(a^2+b^2) ≤ d*a*b := by
  have hab : |a*b| ≤ (a^2+b^2)/2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]
  have hprod : |d*a*b| ≤ (1/80:ℝ)*(a^2+b^2) := by
    calc
      |d*a*b| = |d| * |a*b| := by simp [abs_mul,mul_assoc]
      _ ≤ (1/40)*((a^2+b^2)/2) := mul_le_mul hd hab (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  linarith [neg_abs_le (d*a*b)]

private theorem near_minkowski_spatial {M : Matrix I I ℝ}
    (hnear : ∀ i j : I, |M i j-minkowskiComponent i j| ≤ 1/40)
    (v : E) (hv : v 0=0) : (7/8:ℝ)*(∑ i : I, (v i)^2) ≤ form M v v := by
  have he (i j : I) :
      minkowskiComponent i j*v i*v j-(1/80:ℝ)*((v i)^2+(v j)^2) ≤ M i j*v i*v j := by
    have hh := pair_error (a:=v i) (b:=v j) (d:=M i j-minkowskiComponent i j) (hnear i j)
    linarith only [show (M i j-minkowskiComponent i j)*v i*v j =
      M i j*v i*v j-minkowskiComponent i j*v i*v j by ring,hh]
  have hs :
      (∑ i : I, ∑ j : I, (minkowskiComponent i j*v i*v j-(1/80:ℝ)*((v i)^2+(v j)^2))) ≤
        ∑ i : I, ∑ j : I, M i j*v i*v j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
  have hsum : (∑ i : I, ∑ j : I, (minkowskiComponent i j*v i*v j-
        (1/80:ℝ)*((v i)^2+(v j)^2)))=(7/8:ℝ)*(∑ i : I, (v i)^2) := by
    simp only [Fin.sum_univ_five,minkowskiComponent]
    norm_num [hv]
    ring
  rw [hsum] at hs
  exact hs

private theorem flat_energy_coercive {M : Matrix I I ℝ} (hsym : M.IsSymm)
    (hnear : ∀ i j : I, |M i j-minkowskiComponent i j| ≤ 1/40) (u : E) :
    (3/8:ℝ)*(∑ i : I, (u i)^2) ≤ MyersPerryRigidity.Far.energy M u := by
  have ht := hnear 0 0
  norm_num [minkowskiComponent] at ht
  have ht' : M 0 0 ≤ -(39/40:ℝ) := by linarith [(abs_le.mp ht).2]
  have hv := near_minkowski_spatial hnear (spatialPart u) (by simp [spatialPart])
  have hn : (∑ i : I,(u i)^2)=(u 0)^2+∑ i : I,(spatialPart u i)^2 := by
    simp [spatialPart,Fin.sum_univ_five]
    ring
  rw [energy_split hsym,hn]
  have htime : (39/40:ℝ)*(u 0)^2 ≤ -M 0 0*(u 0)^2 := by
    simpa only [neg_neg] using mul_le_mul_of_nonneg_right (neg_le_neg ht') (sq_nonneg (u 0))
  linarith only [htime,hv,sq_nonneg (u 0),
    Finset.sum_nonneg (s := (Finset.univ : Finset I)) (fun i _ => sq_nonneg (spatialPart u i))]

private theorem flat_speed {M : Matrix I I ℝ} (hsym : M.IsSymm)
    (hnear : ∀ i j : I, |M i j-minkowskiComponent i j| ≤ 1/40) (v : Vec5) :
    ‖v‖^2 ≤ 8*form M (coords v) (coords v)+32*(form M (coords v) (e 0))^2 := by
  have hh := flat_energy_coercive hsym hnear (coords v)
  have hslot : (coords v 0)^2 ≤ ∑ i : I,(coords v i)^2 :=
    Finset.single_le_sum (f := fun i => (coords v i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  change (3/8:ℝ)*(∑ i : I,(coords v i)^2) ≤ form M (coords v) (coords v) -
    2*(coords v 0)*form M (coords v) (e 0) at hh
  rw [MyersPerryRigidity.Far.norm_sq]
  linarith only [hh,hslot,sq_nonneg (coords v 0+4*form M (coords v) (e 0))]

private theorem far_velocity {ν ε : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    (hc : Close ν g (reference ν) ε) (hε : ε≤1/80) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y : Vec5, y ∈ ringExterior ν → R ≤ spatialSize (coords y) →
      ∀ v : Vec5, ‖v‖^2 ≤ 8*form (g (coords y)) (coords v) (coords v)+
        32*(form (g (coords y)) (coords v) (e 0))^2 := by
  obtain ⟨R,hR⟩ := reference_asymptotic hν hν1 (1/80) (by norm_num)
  refine ⟨max R 1,(zero_le_one.trans (le_max_right R 1)),fun y hy hfar v => ?_⟩
  have hnear (i j : I) : |g (coords y) i j-minkowskiComponent i j| ≤ 1/40 := by
    have h1 := (hc (coords y) (show 1 < rho ν (coords y) from hy).le i j).1
    have h2 := hR (coords y) ((le_max_left R 1).trans hfar) i j
    calc
      |g (coords y) i j-minkowskiComponent i j| =
          |(g (coords y) i j-reference ν (coords y) i j)+(reference ν (coords y) i j-minkowskiComponent i j)| := by
        congr 1
        ring
      _ ≤ |g (coords y) i j-reference ν (coords y) i j|+
          |reference ν (coords y) i j-minkowskiComponent i j| := abs_add_le _ _
      _ ≤ 1/40 := by linarith
  exact flat_speed (h.symmetric _ (h.covers _ (show 1 < rho ν (coords y) from hy).le)) hnear v

private theorem boundedOrbits {ν ε : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    (hc : Close ν g (reference ν) ε) (hε : ε ≤ 1/80)
    {Z : VecField5} (hz : StationaryKilling (g ∘ coords) (ringExterior ν) Z)
    (P : PeriodicExteriorSeed ν Z) {x : Vec5} (hx : x ∉ P.region) :
    ∃ C, 0 ≤ C ∧ ∀ (d : ℝ) (f : ℝ → Vec5),
      solution Z (ringExterior ν) f (Ioo (-d) d) → f 0=x →
        ∀ t ∈ Ioo (-d) d, ‖Z (f t)‖ ≤ C := by
  obtain ⟨δ,hδ,hi⟩ := P.covers
  obtain ⟨R,hR,hfar⟩ := far_velocity hν hν1 h hc hε
  obtain ⟨C,hC,hnear⟩ := bound_on_spatial_section hν hR hδ hz
  refine ⟨C+|control (g ∘ coords) Z x|+1,by positivity,fun d f hf h₀ t ht => ?_⟩
  rcases le_total (spatialSize (coords (f t))) R with hsmall|hlarge
  · have hh := hnear (f t) (lowerLevel hν hz P hi (by rwa [h₀]) hf ht) hsmall
    linarith [abs_nonneg (control (g ∘ coords) Z x)]
  · have hzero : (0:ℝ) ∈ Ioo (-d) d := ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
    have hh : ‖Z (f t)‖^2 ≤ control (g ∘ coords) Z (f t) :=
      hfar _ (hf t ht).2 hlarge _
    rw [control_constant (ringPatch hν h) hz hf ht hzero,h₀] at hh
    linarith only [hC,hh,le_abs_self (control (g ∘ coords) Z x),sq_nonneg (‖Z (f t)‖-1/2)]

private theorem ringAllTimes {ν ε : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    (hc : Close ν g (reference ν) ε) (hε : ε ≤ 1/80)
    {Z : VecField5} (hz : StationaryKilling (g ∘ coords) (ringExterior ν) Z)
    (P : PeriodicExteriorSeed ν Z) {x : Vec5} (hx : x ∈ ringExterior ν) {T : ℝ} (hT : 0 ≤ T) :
    spans Z (ringExterior ν) x T := by
  by_cases hx' : x ∈ P.region
  · exact ⟨T+1,fun s => P.flow s x,lt_add_of_pos_right _ one_pos,
      fun s _ => seedOrbit P hx' s (mem_univ _),P.flow_zero _ hx'⟩
  obtain ⟨δ,hδ,hi⟩ := P.covers
  obtain ⟨C,hC,hb⟩ := boundedOrbits hν hν1 h hc hε hz P hx'
  let K := Metric.closedBall x (C*T) ∩ {y : Vec5 | 1+δ ≤ ringLevel ν y}
  have hk : IsCompact K :=
    (isCompact_closedBall x _).inter_right (isClosed_le continuous_const (ringLevel_continuous hν))
  have hs : K ⊆ ringExterior ν := fun _ hy => (lt_add_of_pos_right _ hδ).trans_le hy.2
  apply (ringSystem hν hz).spans_of_confined hT hk hs
  refine ⟨⟨Metric.mem_closedBall_self (mul_nonneg hC hT),
    le_of_not_gt fun h' => hx' (hi ⟨hx,h'⟩)⟩,fun d f hf h₀ t ht ht' =>
      ⟨?_,lowerLevel hν hz P hi (by rwa [h₀]) hf ht⟩⟩
  have hzero : (0:ℝ) ∈ Ioo (-d) d := ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => Z (f t)) (fun _ hu => (hf _ hu).1.hasDerivWithinAt)
    (hb _ f hf h₀) (convex_Ioo _ _) hzero ht
  rw [h₀,sub_zero,Real.norm_eq_abs] at hh
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact hh.trans (mul_le_mul_of_nonneg_left ht' hC)

/-- The actual field is complete on the entire exterior. -/
theorem ring_complete {ν ε : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    (hc : Close ν g (reference ν) ε) (hε : ε ≤ 1/80)
    {Z : VecField5} (hz : StationaryKilling (g ∘ coords) (ringExterior ν) Z)
    (P : PeriodicExteriorSeed ν Z) : Solves Z (ringExterior ν) (run Z (ringExterior ν)) := by
  have hall (x) (hx : x ∈ ringExterior ν) :=
    (ringSystem hν hz).canonical (x := x) (fun _ ht => ringAllTimes hν hν1 h hc hε hz P hx ht)
  exact ⟨open_ringExterior hν,hz.smooth,fun t y hy => ((hall y hy).1 _ (mem_univ t)).2,
    fun y hy => (hall _ hy).2,fun y hy t => ((hall y hy).1 _ (mem_univ t)).1⟩

private theorem ringExterior_connected {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) :
    IsConnected (ringExterior ν) := by
  have he : coords.symm '' exterior ν=ringExterior ν := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change coords (coords.symm y) ∈ exterior ν
      simpa only [coords.apply_symm_apply] using hy
    · intro hx
      exact ⟨coords x,hx,coords.symm_apply_apply x⟩
  rw [← he]
  exact (Toroidal.exterior_connected hν hν1).image _ coords.symm.continuous.continuousOn

private theorem seed_nonempty {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1) {Z : VecField5}
    (P : PeriodicExteriorSeed ν Z) : P.region.Nonempty := by
  obtain ⟨δ,hδ,hi⟩ := P.covers
  let c := min (1+δ) ν⁻¹
  have hc : 1 < c := lt_min (lt_add_of_pos_right _ hδ) ((one_lt_inv₀ hν).mpr hν1)
  obtain ⟨x,hx⟩ := (Toroidal.band_pathConnected hν zero_le_one hc (min_le_right _ _)).nonempty
  refine ⟨coords.symm x,hi ?_⟩
  change 1 < rho ν (coords (coords.symm x)) ∧ rho ν (coords (coords.symm x)) < 1+δ
  rw [coords.apply_symm_apply]
  exact ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩

private theorem ringIntegerPeriods {ν : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    {Z : VecField5} (hz : StationaryKilling (g ∘ coords) (ringExterior ν) Z)
    (P : PeriodicExteriorSeed ν Z) {F : ℝ → VecField5} (d : Solves Z (ringExterior ν) F)
    (s : ℝ) : (∀ x ∈ ringExterior ν,F s x=x) ↔ ∃ n : ℤ, s=n := by
  rw [← P.kernel]
  have ha : EqOn (F s) (P.flow s) P.region :=
    fun x hx => d.agree (P.inside hx) (seedOrbit P hx) (P.flow_zero x hx) s
  constructor
  · intro hs x hx
    exact (ha hx).symm.trans (hs _ (P.inside hx))
  · intro hs
    have hf : MyersPerryRigidity.Rigid.Preserves (g ∘ coords) (ringExterior ν) (F s) :=
      ⟨d.joint.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨mem_univ _,hx⟩),
        d.maps s,fun _ hx => d.isometry (ringPatch hν h) hx (fun t => hz.killing _ (d.maps t hx)) s⟩
    obtain ⟨q,hq⟩ := seed_nonempty hν hν1 P
    have he : EqOn (F s) id P.region := fun x hx => (ha hx).trans (hs x hx)
    have hnear := he.eventuallyEq_of_mem (P.open_region.mem_nhds hq)
    have hjet : q ∈ MyersPerryRigidity.Rigid.fixedJets (F s) :=
      ⟨he hq,hnear.fderiv_eq.trans fderiv_id⟩
    have hprop := hf.propagate (ringPatch hν h)
      (ringExterior_connected hν hν1).isPreconnected subset_rfl
      ⟨q,P.inside hq,hjet⟩
    exact fun x hx => (hprop hx).1

private theorem ringCommute {ν : ℝ} {Z : VecField5} {F : ℝ → VecField5}
    (d : Solves Z (ringExterior ν) F) (hz : stationaryOn Z (ringExterior ν))
    (s t : ℝ) {x : Vec5} (hx : x ∈ ringExterior ν) :
    F s (translate t x)=translate t (F s x) := by
  apply d.agree (f := fun a => translate t (F a x)) (exterior_translate t hx) _ (by rw [d.initial _ hx])
  intro a _
  rw [hz _ (d.maps a hx)]
  exact ⟨(d.ode _ hx _).add_const _,exterior_translate t (d.maps _ hx)⟩

private theorem ringReindex {ν : ℝ} {x : E} (hx : x ∈ exterior ν) : coords.symm x ∈ ringExterior ν := by
  change coords (coords.symm x) ∈ exterior ν
  rwa [coords.apply_symm_apply]

private theorem ringJacAction {ν : ℝ} {Z : VecField5} {F : ℝ → VecField5}
    (d : Solves Z (ringExterior ν) F) (t : ℝ) {x : E} (hx : x ∈ exterior ν)
    (u : E) : fderiv ℝ (action F t) x u=coords (fderiv ℝ (F t) (coords.symm x) (coords.symm u)) := by
  have hs : ContDiffOn ℝ ∞ (F t) (ringExterior ν) :=
    d.joint.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨mem_univ _,hx⟩)
  have hd := (hs.contDiffAt (d.openSet.mem_nhds (ringReindex hx))).differentiableAt (by simp)
  rw [action,fderiv_comp _ coords.differentiableAt (hd.comp _ coords.symm.differentiableAt),
    fderiv_comp _ hd coords.symm.differentiableAt,ContinuousLinearEquiv.fderiv,ContinuousLinearEquiv.fderiv]
  rfl

/-- A complete, effective periodic isometric action in the literal public
Cartesian coordinates, starting from any actual periodic exterior seed
of the already extended stationary Killing field. -/
theorem rotation_of_periodic_seed {ν ε : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    {g : MetricField} {U : Set E} (h : StationaryVacuum ν g U)
    (hc : Close ν g (reference ν) ε) (hε : ε ≤ 1/80)
    {Z : VecField5} (hz : StationaryKilling (g ∘ coords) (coords ⁻¹' exterior ν) Z)
    (P : PeriodicExteriorSeed ν Z) : ∃ F, Rotation ν g F := by
  let F := run Z (ringExterior ν)
  have d : Solves Z (ringExterior ν) F := ring_complete hν hν1 h hc hε hz P
  have hk (s : ℝ) := ringIntegerPeriods hν hν1 h hz P d s
  refine ⟨action F, ?_,fun s _ hx => d.maps s (ringReindex hx),?_,?_,?_,?_,?_⟩
  · exact coords.contDiff.comp_contDiffOn (d.joint.comp
      (contDiffOn_fst.prodMk (coords.symm.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun _ hx => ⟨mem_univ _,ringReindex hx.2⟩))
  · intro x hx
    simp only [action,Function.comp_apply,d.initial _ (ringReindex hx),coords.apply_symm_apply]
  · intro s t x hx
    simp only [action,Function.comp_apply,coords.symm_apply_apply,d.add s t (ringReindex hx)]
  · intro s
    rw [← hk s]
    constructor
    · intro hs x hx
      have he := hs _ (show coords x ∈ exterior ν from hx)
      simp only [action,Function.comp_apply,coords.symm_apply_apply] at he
      exact coords.injective he
    · intro hs x hx
      simp only [action,Function.comp_apply,hs _ (ringReindex hx),coords.apply_symm_apply]
  · intro s t x hx
    have he : coords.symm (shift t x)=translate t (coords.symm x) := by
      apply coords.injective
      simp only [MyersPerryRigidity.coords_translate,coords.apply_symm_apply]
      rfl
    simp only [action,Function.comp_apply,he,ringCommute d hz.stationary s t (ringReindex hx),
      MyersPerryRigidity.coords_translate]
    rfl
  · intro s x hx u v
    have hi := ringReindex hx
    have hh := d.isometry (ringPatch hν h) hi (fun t => hz.killing _ (d.maps _ hi))
      s (coords.symm u) (coords.symm v)
    rw [ringJacAction d s hx,ringJacAction d s hx]
    have he (M : Matrix I I ℝ) (u v : Vec5) :
        bilinForm5 M u v=form M (coords u) (coords v) := rfl
    simpa only [he,coords.apply_symm_apply,Function.comp_apply,action] using hh

end TruthMines.Results.BlackRingRigidity
