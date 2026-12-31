/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLocalizedTestProperties
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicRadialTransportWeight
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarWaveCutoff
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLeadingKilling

/-!
# Exact equations of the localized actual variations

Multiplication by the radial phase and the true angular partition
does not introduce a generator derivative of the cutoff. The
inhomogeneous helical term is precisely the angular derivative of
the partition function. The conjugated radial transport equation
has only the derivative of the radial cutoff as an additional
term. These identities hold for the actual compact extensions on
the genuine open logarithmic chart.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open NormalChart4 TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma frameSlotAction_scalar_mul (C:Matrix I I ℝ) (r:ℝ)
    (t:I→(Fin 3→I)→ℝ) (a:I) (b:Fin 3→I):
    frameSlotAction5 C (fun i j=>r*t i j) a b=r*frameSlotAction5 C t a b:=by
  unfold frameSlotAction5
  rw [mul_sub]
  simp only [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _=>by ring
  · exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring

lemma coordinateScalarWave_eqOn {V:Set E} (ho:IsOpen V) (m:MetricField)
    {u v:E→ℝ} (he:EqOn u v V) {z:E} (hz:z∈V):
    coordinateScalarWave m u z=coordinateScalarWave m v z:=by
  have hD(a:I):EqOn (D a u) (D a v) V:=fun y hy=>
    D_congr_nhds (by filter_upwards [ho.mem_nhds hy] with x hx;exact he hx) a
  have hD2(a b:I):D a (D b u) z=D a (D b v) z:=
    D_congr_nhds (by filter_upwards [ho.mem_nhds hz] with x hx;exact hD b hx) a
  unfold coordinateScalarWave
  simp only [hD2,fun a=>hD a hz]

namespace HorizonShell4.AngularPartition.PreparedPiece
variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

def localCutoff (T:ℝ) (N:ℕ) (z:E):ℝ:=A.angularWeight z*tailCutoff T N (z 1)

lemma localCutoff_smooth (Γ:E4→ℝ) (T:ℝ) (N:ℕ):
    ContDiffOn ℝ ∞ (A.localCutoff T N) (A.P.logDomain Γ):=
  (A.angularWeight_smooth Γ).mul (((tailCutoff_smooth T N).comp
    (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff).contDiffOn)

lemma angularWeight_D_zero {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E} (hz:z∈A.P.logDomain Γ)
    (a:I) (ha:a=0∨a=1):D a A.angularWeight z=0:=by
  have hd:=((A.angularWeight_smooth Γ).contDiffAt ((A.P.log_open hg).mem_nhds hz)).differentiableAt (by simp)
  rcases ha with rfl|rfl
  · exact D_zero_of_line_const hd 0 (fun s=>A.angularWeight_time z s)
  · exact D_zero_of_line_const hd 1 (fun s=>A.angularWeight_radial z s)

lemma localCutoff_D {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E} (hz:z∈A.P.logDomain Γ)
    (T:ℝ) (N:ℕ) (a:I):
    D a (A.localCutoff T N) z=D a A.angularWeight z*tailCutoff T N (z 1)+
      A.angularWeight z*(if a=1 then deriv (tailCutoff T N) (z 1) else 0):=by
  unfold localCutoff
  have hsm:ContDiffOn ℝ ∞ (fun y:E=>tailCutoff T N (y 1)) (A.P.logDomain Γ):=
    (((tailCutoff_smooth T N).comp (ContinuousLinearMap.proj (1:I):E→L[ℝ]ℝ).contDiff).contDiffOn)
  rw [D_product (A.P.log_open hg) (A.angularWeight_smooth Γ) hsm hz a,
    cylRadialFunction_D ((tailCutoff_smooth T N).differentiable (by simp) _).hasDerivAt]

lemma localCutoff_D_radial {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E} (hz:z∈A.P.logDomain Γ)
    (T:ℝ) (N:ℕ):
    D 1 (A.localCutoff T N) z=A.angularWeight z*deriv (tailCutoff T N) (z 1):=by
  rw [A.localCutoff_D hg hz,A.angularWeight_D_zero hg hz 1 (Or.inr rfl),ite_eq_left rfl,zero_mul,zero_add]

lemma localCutoff_D_time {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z:E} (hz:z∈A.P.logDomain Γ)
    (T:ℝ) (N:ℕ):D 0 (A.localCutoff T N) z=0:=by
  rw [A.localCutoff_D hg hz,A.angularWeight_D_zero hg hz 0 (Or.inl rfl)]
  norm_num

lemma localizedVariation_phase_eq (Γ:E4→ℝ) (sgn α β ε T:ℝ) (N:ℕ)
    (q:SubsonicVariationIndex) (z:E):
    A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) q z=
      Real.exp (subsonicLogPhase α β ε (z 1))*(A.localCutoff T N z*A.P.logVariation Γ sgn q z):=by
  unfold localizedVariation localCutoff
  ring

theorem localizedVariation_scaled_derivative {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (α β ε:ℝ) (hε:0<ε)
    (T:ℝ) (N:ℕ) (q:SubsonicVariationIndex)
    {u:E→ℝ} (hu:EqOn u (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) q) (A.P.logDomain Γ))
    {z:E} (hz:z∈A.P.logDomain Γ) (a:I):
    D a u z=Real.exp (subsonicLogPhase α β ε (z 1))*
      (A.localCutoff T N z*D a (A.P.logVariation Γ sgn q) z+
        (D a (A.localCutoff T N) z+(if a=1 then subsonicLogSlope α β ε (z 1) else 0)*
          A.localCutoff T N z)*A.P.logVariation Γ sgn q z) :=by
  let V:=A.P.logDomain Γ
  let f:=fun z:E=>Real.exp (subsonicLogPhase α β ε (z 1))
  let φ:=A.localCutoff T N
  let v:=A.P.logVariation Γ sgn q
  have ho:=A.P.log_open hg
  have hf:ContDiffOn ℝ ∞ f V:=((cylLogPhase_coeff (P:=HorizonShell4.period Ω)
    (α:=α) (β:=β) hε).smooth.exp).contDiffOn
  have hφ:=A.localCutoff_smooth Γ T N
  have hv:=A.P.logVariation_smooth hg hΩ A.periodic hs q
  have he:u=ᶠ[𝓝 z](fun y=>f y*(φ y*v y)):=by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact (hu hy).trans (A.localizedVariation_phase_eq Γ sgn α β ε T N q y)
  rw [D_congr_nhds he,D_product ho hf (hφ.mul hv) hz a,D_product ho hφ hv hz a]
  have hdf:D a f z=if a=1 then f z*subsonicLogSlope α β ε (z 1) else 0:=
    cylRadialFunction_D ((subsonicLogPhase_hasDerivAt α β ε (z 1) hε).exp) a
  rw [hdf]
  change _=f z*(φ z*D a v z+(D a φ z+(if a=1 then _ else 0)*φ z)*v z)
  split_ifs <;> ring

theorem localizedVariation_radial_eq {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (α β ε:ℝ) (hε:0<ε)
    (T:ℝ) (N:ℕ) (q:SubsonicVariationIndex)
    {u:E→ℝ} (hu:EqOn u (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) q) (A.P.logDomain Γ))
    {z:E} (hz:z∈A.P.logDomain Γ):
    D 1 u z-subsonicLogSlope α β ε (z 1)*u z=
      Real.exp (subsonicLogPhase α β ε (z 1))*A.angularWeight z*
        (tailCutoff T N (z 1)*D 1 (A.P.logVariation Γ sgn q) z+
          deriv (tailCutoff T N) (z 1)*A.P.logVariation Γ sgn q z):=by
  rw [A.localizedVariation_scaled_derivative hg hΩ hs α β ε hε T N q hu hz 1,
    ite_eq_left rfl,A.localCutoff_D_radial hg hz,hu hz,A.localizedVariation_phase_eq]
  unfold localCutoff;ring

theorem localizedVariation_wave_eq {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ)
    (sgn α β ε T:ℝ) (N:ℕ) (q:SubsonicVariationIndex)
    {u:E→ℝ} (hu:EqOn u (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) q) (A.P.logDomain Γ))
    {z:E} (hz:z∈A.P.logDomain Γ):
    coordinateScalarWave ((p.chart i).chartLogMetric g Γ sgn)
      (fun y=>Real.exp (-subsonicLogPhase α β ε (y 1))*u y) z=
      coordinateScalarWave ((p.chart i).chartLogMetric g Γ sgn)
        (fun y=>A.localCutoff T N y*A.P.logVariation Γ sgn q y) z:=by
  apply coordinateScalarWave_eqOn (A.P.log_open hg) _ _ hz
  intro y hy
  change Real.exp (-subsonicLogPhase α β ε (y 1))*u y=_
  rw [hu hy,A.localizedVariation_phase_eq,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem localizedCurvature_helical_eq {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) (α β ε:ℝ) (hε:0<ε)
    (T:ℝ) (N:ℕ) (us:(I×(Fin 3→I))→E→ℝ)
    (hu:∀ q,EqOn (us q) (A.localizedVariation Γ sgn T N (subsonicLogPhase α β ε) (.curv q.1 q.2)) (A.P.logDomain Γ))
    {z:E} (hz:z∈A.P.logDomain Γ)
    (hy:(p.chart i).chartAffineFromLog Γ sgn z∈radialCylinder A.U A.R)
    (a:I) (b:Fin 3→I):
    let c:=p.chart i
    let C:=c.helicalGenerator Ω (c.chartAffineFromLog Γ sgn z)
    sgn*D 0 (us (a,b)) z+Ω*∑ j:Fin 3,c.chartRotGenerator z j*D (angularIndex j) (us (a,b)) z-
      frameSlotAction5 C (fun a' b'=>us (a',b') z) a b=
      Real.exp (subsonicLogPhase α β ε (z 1))*tailCutoff T N (z 1)*
        (Ω*∑ j:Fin 3,c.chartRotGenerator z j*D (angularIndex j) A.angularWeight z)*
        A.P.logVariation Γ sgn (.curv a b) z :=by
  intro c C
  let f:=Real.exp (subsonicLogPhase α β ε (z 1))
  let φ:=A.localCutoff T N z
  let v:=A.P.logVariation Γ sgn (.curv a b)
  have hactual:=A.P.logCurvature_helical hg hΩ A.periodic A.open_U A.R_pos A.R_le A.eta_pos
    A.sub A.maps A.overlap hs hz hy a b
  have hslot:frameSlotAction5 C (fun a' b'=>us (a',b') z) a b=
      (f*φ)*frameSlotAction5 C (fun a' b'=>A.P.logVariation Γ sgn (.curv a' b') z) a b:=by
    have he:(fun a' b'=>us (a',b') z)=
        (fun a' b'=>(f*φ)*A.P.logVariation Γ sgn (.curv a' b') z):=by
      funext a' b'
      rw [hu (a',b') hz,A.localizedVariation_phase_eq];unfold f φ;ring
    rw [he,frameSlotAction_scalar_mul]
  have htime:D 0 (us (a,b)) z=(f*φ)*D 0 v z:=by
    rw [A.localizedVariation_scaled_derivative hg hΩ hs α β ε hε T N (.curv a b) (hu (a,b)) hz 0,
      A.localCutoff_D_time hg hz,ite_eq_right (by decide:(0:I)≠1)]
    unfold f φ v;ring
  have hang(j:Fin 3):D (angularIndex j) (us (a,b)) z=
      f*(φ*D (angularIndex j) v z+
        D (angularIndex j) A.angularWeight z*tailCutoff T N (z 1)*v z):=by
    have h1:angularIndex j≠1:=by fin_cases j <;> decide
    rw [A.localizedVariation_scaled_derivative hg hΩ hs α β ε hε T N (.curv a b) (hu (a,b)) hz _,
      A.localCutoff_D hg hz,ite_eq_right h1]
    simp only [ite_eq_right h1]
    unfold f φ v;ring
  rw [htime,hslot]
  simp_rw [hang]
  have hsumeq:(∑ j:Fin 3,c.chartRotGenerator z j*
      (f*(φ*D (angularIndex j) v z+D (angularIndex j) A.angularWeight z*tailCutoff T N (z 1)*v z)))=
      f*φ*(∑ j:Fin 3,c.chartRotGenerator z j*D (angularIndex j) v z)+
        f*tailCutoff T N (z 1)*v z*(∑ j:Fin 3,c.chartRotGenerator z j*D (angularIndex j) A.angularWeight z):=by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _=>by ring
  rw [hsumeq]
  change sgn*(f*φ*D 0 v z)+Ω*(f*φ*(∑ j:Fin 3,c.chartRotGenerator z j*D (angularIndex j) v z)+
    f*tailCutoff T N (z 1)*v z*(∑ j:Fin 3,c.chartRotGenerator z j*D (angularIndex j) A.angularWeight z))-
      f*φ*frameSlotAction5 C (fun a' b'=>A.P.logVariation Γ sgn (.curv a' b') z) a b=_
  rw [←hactual]
  unfold f v
  ring

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
