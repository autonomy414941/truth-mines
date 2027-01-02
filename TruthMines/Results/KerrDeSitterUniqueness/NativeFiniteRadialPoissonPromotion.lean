/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeConcreteFiniteRadialRestriction
public import TruthMines.Results.KerrDeSitterUniqueness.NativeStrongQuantitativeHolderPromotion
import all TruthMines.Results.KerrDeSitterUniqueness.NativeConcreteFiniteRadialLift
import Mathlib.Tactic

/-! # One quantitative higher Poisson step through the true radial lifts

The current signed-plane representatives are matched before lifting.
Lifting on a half-radius square uses only the matched ball, since both
coordinate displacements are at most half the matching radius. The
strong equation is on the actual lifted half-radius ball. The verified
interior quantitative Schauder step and signed meridional restriction
produce the next-order representative, without losing a derivative or
Hölder exponent. The only constants depend on the fixed radius, order,
exponent and actual block/section maps, not the fields or signed center.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped NNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

local notation "E₆" => Euclidean 6
local notation "E₇" => Euclidean 7
local notation "E₈" => Euclidean 8

/-- Actual evenness in both coordinates of the signed local square. -/
def UnitWindowDoubleEvenOn (p:OrbitPlane→ℝ)(b:ℝ):Prop :=
  (∀d s,|d|≤b→|s|≤b→p (-d,s)=p (d,s))∧
  (∀d s,|d|≤b→|s|≤b→p (d,-s)=p (d,s))

/-- Actual normal-first evenness in the local square about a signed
tangential center. -/
def UnitWindowSingleEvenOn (p:OrbitPlane→ℝ)(t b:ℝ):Prop :=
  ∀d s,|d|≤b→|s-t|≤b→p (-d,s)=p (d,s)

private theorem micro_mem_translated {d s t b:ℝ}
    (hd:|d|≤b/2)(hs:|s-t|≤b/2):
    microscopicEuclidean (d,s)∈closedBall (microscopicEuclidean (0,t)) b:=by
  have he:microscopicEuclidean (d,s)-microscopicEuclidean (0,t)=microscopicEuclidean (d,s-t):=by
    ext i
    fin_cases i <;> simp [microscopicEuclidean]
  rw [mem_closedBall,dist_eq_norm,he]
  exact (microscopicEuclidean_norm_le _).trans (by dsimp;linarith)

private theorem micro_mem_centered {d s b:ℝ}(hd:|d|≤b/2)(hs:|s|≤b/2):
    microscopicEuclidean (d,s)∈closedBall (0:E₂) b:=by
  rw [mem_closedBall,dist_zero_right]
  exact (microscopicEuclidean_norm_le _).trans (by dsimp;linarith)

private theorem rep_at_micro {m:ℕ}{α:ℝ≥0}{p:OrbitPlane→ℝ}
    {U:BoundedHolder E₂ ℝ m α}{K:Set E₂}(hU:EqOn U (p∘euclideanPlane) K)
    {v:OrbitPlane}(hv:microscopicEuclidean v∈K):U (microscopicEuclidean v)=p v:=by
  have h:=hU hv
  have H:euclideanPlane (microscopicEuclidean v)=v:=by
    rw [euclideanPlane_apply];rfl
  simpa only [Function.comp_apply,H] using h

private theorem packed_double_parity {m:ℕ}{α:ℝ≥0}{p:OrbitPlane→ℝ}{b:ℝ}
    (hb:0<b)(he:UnitWindowDoubleEvenOn p b)
    {U:BoundedHolder E₂ ℝ m α}(hU:EqOn U (p∘euclideanPlane) (closedBall 0 b)):
    UnitWindowDoubleEvenOn (U∘microscopicEuclidean) (b/2):=by
  constructor
  · intro d s hd hs
    change U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s))
    rw [rep_at_micro hU (micro_mem_centered (by simpa only [abs_neg] using hd) hs),
      rep_at_micro hU (micro_mem_centered hd hs)]
    exact he.1 d s (by linarith) (by linarith)
  · intro d s hd hs
    change U (microscopicEuclidean (d,-s))=U (microscopicEuclidean (d,s))
    rw [rep_at_micro hU (micro_mem_centered hd (by simpa only [abs_neg] using hs)),
      rep_at_micro hU (micro_mem_centered hd hs)]
    exact he.2 d s (by linarith) (by linarith)

private theorem packed_single_parity {m:ℕ}{α:ℝ≥0}{p:OrbitPlane→ℝ}{t b:ℝ}
    (hb:0<b)(he:UnitWindowSingleEvenOn p t b)
    {U:BoundedHolder E₂ ℝ m α}
    (hU:EqOn U (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)):
    UnitWindowSingleEvenOn (U∘microscopicEuclidean) t (b/2):=by
  intro d s hd hs
  change U (microscopicEuclidean (-d,s))=U (microscopicEuclidean (d,s))
  rw [rep_at_micro hU (micro_mem_translated (by simpa only [abs_neg] using hd) hs),
    rep_at_micro hU (micro_mem_translated hd hs)]
  exact he d s (by linarith) (by linarith)

private theorem projection_norm_le {E X Y:Type*}
    [NormedAddCommGroup E][NormedSpace ℝ E]
    [NormedAddCommGroup X][NormedSpace ℝ X]
    [NormedAddCommGroup Y][NormedSpace ℝ Y]
    (A:E→L[ℝ](X×Y))(hA:‖A‖≤1)(z:E):
    ‖(A z).1‖≤‖z‖∧‖(A z).2‖≤‖z‖:=by
  have H:‖A z‖≤‖z‖:=by
    calc
      ‖A z‖≤‖A‖*‖z‖:=A.le_opNorm z
      _≤1*‖z‖:=mul_le_mul_of_nonneg_right hA (norm_nonneg _)
      _=_:=one_mul _
  rw [Prod.norm_def] at H
  exact ⟨(le_max_left _ _).trans H,(le_max_right _ _).trans H⟩

private theorem promote_norm {a f u v w z CA CF CS:ℝ}
    (ha:0≤a)(hf:0≤f)(_hCA:0≤CA)(_hCF:0≤CF)(hCS:0≤CS)
    (hu:u≤CA*a)(hv:v≤CF*f)(hw:w≤CS*(u+v))(hz:z≤2*w):
    z≤2*CS*max CA CF*(a+f):=by
  calc
    z≤2*w:=hz
    _≤2*(CS*(u+v)):=mul_le_mul_of_nonneg_left hw (by norm_num)
    _≤2*(CS*(CA*a+CF*f)):=by gcongr
    _≤2*(CS*(max CA CF*a+max CA CF*f)):=by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _=_:=by ring

/-- One actual quantitative Poisson promotion through a pair of radial
blocks and its true signed Euclidean section. The constants are chosen
before all fields. In particular, no global bound on a coordinate,
quotient or representative outside the matched ball is inferred. -/
theorem exists_finiteLocal_doubleRadial_poisson_promotion
    {n:ℕ}{X Y:Type*}
    [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][Nontrivial X]
    [NormedAddCommGroup Y][InnerProductSpace ℝ Y][FiniteDimensional ℝ Y][Nontrivial Y]
    (A:Euclidean n→L[ℝ](X×Y))(hA:‖A‖≤1)
    (J:E₂→L[ℝ]Euclidean n)(hJ:∀z,‖J z‖=‖z‖)
    (hP:∀z:E₂,(‖(A (J z)).1‖,‖(A (J z)).2‖)=(|z 0|,|z 1|))
    (hn:0<n)(m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1){b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      UnitWindowDoubleEvenOn p b→UnitWindowDoubleEvenOn f b→
      EqOn U (p∘euclideanPlane) (closedBall 0 b)→
      EqOn F (f∘euclideanPlane) (closedBall 0 b)→
      ContDiff ℝ 2 (fun z=>p (‖(A z).1‖,‖(A z).2‖))→
      (∀z∈ball (0:Euclidean n) (b/2),
        Δ (fun w=>p (‖(A w).1‖,‖(A w).2‖)) z=f (‖(A z).1‖,‖(A z).2‖))→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,
        EqOn W (p∘euclideanPlane) (closedBall 0 (b/8))∧‖W‖≤C*(‖U‖+‖F‖):=by
  obtain ⟨CA,hCA,HA⟩:=exists_finiteLocal_packed_doubleRadial_bound A hA (m+1) α hα hα₁.le
  obtain ⟨CF,hCF,HF⟩:=exists_finiteLocal_packed_doubleRadial_bound A hA m α hα hα₁.le
  obtain ⟨CS,hCS,HS⟩:=euclidean_local_strong_poisson_schauder_of_representatives_quantitative
    (n:=n) (m:=m) hn hα hα₁ (show 0<b/4 by positivity) 0
  refine ⟨2*CS*max CA CF,by positivity,?_⟩
  intro p f U F hp hf hU hF hps hEq
  let P:Euclidean n→OrbitPlane:=fun z=>(‖(A z).1‖,‖(A z).2‖)
  have hUp:=packed_double_parity hb hp hU
  have hFp:=packed_double_parity hb hf hF
  obtain ⟨UL,hUL,hULn⟩:=HA U (b/2) (by positivity) (by linarith) hUp.1 hUp.2
  obtain ⟨FL,hFL,hFLn⟩:=HF F (b/2) (by positivity) (by linarith) hFp.1 hFp.2
  have hProj(z:Euclidean n)(hz:z∈closedBall 0 (b/2)):
      microscopicEuclidean (P z)∈closedBall 0 b:=by
    have H:=projection_norm_le A hA z
    have hz':‖z‖≤b/2:=by simpa only [mem_closedBall,dist_zero_right] using hz
    apply micro_mem_centered
    · exact (abs_of_nonneg (norm_nonneg _)).trans_le (H.1.trans hz')
    · exact (abs_of_nonneg (norm_nonneg _)).trans_le (H.2.trans hz')
  have hUL':EqOn UL (p∘P) (closedBall 0 (b/2)):=fun z hz=>
    (hUL hz).trans (rep_at_micro hU (hProj z hz))
  have hFL':EqOn FL (f∘P) (closedBall 0 (b/2)):=fun z hz=>
    (hFL hz).trans (rep_at_micro hF (hProj z hz))
  have hs:closedBall (0:Euclidean n) (5*(b/4)/4)⊆closedBall 0 (b/2):=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨W,hW,_,hWn⟩:=HS (p∘P) (f∘P) UL FL hps (hUL'.mono hs) (hFL'.mono hs)
    (by simpa only [Function.comp_def,P,show 2*(b/4)=b/2 by ring] using hEq)
  have hW':EqOn W (p∘P) (closedBall 0 (b/8)):=hW.mono (closedBall_subset_ball (by linarith))
  obtain ⟨Z,hZ,hZn⟩:=finiteLocal_doubleRadial_restrict J hJ P hP hα₁.le p (b/8)
    (fun d s hd hs=>hp.1 d s (by linarith) (by linarith))
    (fun d s hd hs=>hp.2 d s (by linarith) (by linarith)) W hW'
  exact ⟨Z,hZ,promote_norm (norm_nonneg _) (norm_nonneg _) hCA hCF hCS hULn hFLn hWn hZn⟩

/-- One actual quantitative Poisson promotion through one radial and
one signed block. The uniform constant precedes the true tangential
center as well as the fields. -/
theorem exists_finiteLocal_singleRadial_poisson_promotion
    {n:ℕ}{X:Type*}
    [NormedAddCommGroup X][InnerProductSpace ℝ X][FiniteDimensional ℝ X][Nontrivial X]
    (A:Euclidean n→L[ℝ](X×ℝ))(hA:‖A‖≤1)
    (J:E₂→L[ℝ]Euclidean n)(hJ:∀z,‖J z‖=‖z‖)
    (hP:∀z:E₂,(‖(A (J z)).1‖,(A (J z)).2)=(|z 0|,z 1))
    (hn:0<n)(m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1){b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(t:ℝ)(p f:OrbitPlane→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      UnitWindowSingleEvenOn p t b→UnitWindowSingleEvenOn f t b→
      EqOn U (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)→
      EqOn F (f∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)→
      ContDiff ℝ 2 (fun z=>p (‖(A z).1‖,t+(A z).2))→
      (∀z∈ball (0:Euclidean n) (b/2),
        Δ (fun w=>p (‖(A w).1‖,t+(A w).2)) z=f (‖(A z).1‖,t+(A z).2))→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,
        EqOn W (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) (b/8))∧
          ‖W‖≤C*(‖U‖+‖F‖):=by
  obtain ⟨CA,hCA,HA⟩:=exists_finiteLocal_normal_first_radial_bound A hA (m+1) α hα hα₁.le
  obtain ⟨CF,hCF,HF⟩:=exists_finiteLocal_normal_first_radial_bound A hA m α hα hα₁.le
  obtain ⟨CS,hCS,HS⟩:=euclidean_local_strong_poisson_schauder_of_representatives_quantitative
    (n:=n) (m:=m) hn hα hα₁ (show 0<b/4 by positivity) 0
  refine ⟨2*CS*max CA CF,by positivity,?_⟩
  intro t p f U F hp hf hU hF hps hEq
  let P:Euclidean n→OrbitPlane:=fun z=>(‖(A z).1‖,(A z).2)
  let Q:Euclidean n→OrbitPlane:=fun z=>((P z).1,t+(P z).2)
  have hUp:=packed_single_parity hb hp hU
  have hFp:=packed_single_parity hb hf hF
  obtain ⟨UL,hUL,hULn⟩:=HA U t (b/2) (by positivity) (by linarith) hUp
  obtain ⟨FL,hFL,hFLn⟩:=HF F t (b/2) (by positivity) (by linarith) hFp
  have hProj(z:Euclidean n)(hz:z∈closedBall 0 (b/2)):
      microscopicEuclidean (Q z)∈closedBall (microscopicEuclidean (0,t)) b:=by
    have H:=projection_norm_le A hA z
    have hz':‖z‖≤b/2:=by simpa only [mem_closedBall,dist_zero_right] using hz
    apply micro_mem_translated
    · exact (abs_of_nonneg (norm_nonneg _)).trans_le (H.1.trans hz')
    · change |t+(A z).2-t|≤b/2
      rw [show t+(A z).2-t=(A z).2 by ring,←Real.norm_eq_abs]
      exact H.2.trans hz'
  have hUL':EqOn UL (p∘Q) (closedBall 0 (b/2)):=fun z hz=>
    (hUL hz).trans (rep_at_micro hU (hProj z hz))
  have hFL':EqOn FL (f∘Q) (closedBall 0 (b/2)):=fun z hz=>
    (hFL hz).trans (rep_at_micro hF (hProj z hz))
  have hs:closedBall (0:Euclidean n) (5*(b/4)/4)⊆closedBall 0 (b/2):=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨W,hW,_,hWn⟩:=HS (p∘Q) (f∘Q) UL FL hps (hUL'.mono hs) (hFL'.mono hs)
    (by simpa only [Function.comp_def,Q,P,show 2*(b/4)=b/2 by ring] using hEq)
  have hW':EqOn W (p∘Q) (closedBall 0 (b/8)):=hW.mono (closedBall_subset_ball (by linarith))
  obtain ⟨Z,hZ,hZn⟩:=finiteLocal_singleRadial_restrict J hJ P hP hα₁.le p t (b/8)
    (fun d s hd hs=>hp d s (by linarith) (by linarith)) W hW'
  exact ⟨Z,hZ,promote_norm (norm_nonneg _) (norm_nonneg _) hCA hCF hCS hULn hFLn hWn hZn⟩

/-- Poisson promotion in the actual 22 double radial chart. -/
theorem exists_finiteLocal_lift22_poisson_promotion (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      UnitWindowDoubleEvenOn p b→UnitWindowDoubleEvenOn f b→
      EqOn U (p∘euclideanPlane) (closedBall 0 b)→
      EqOn F (f∘euclideanPlane) (closedBall 0 b)→
      ContDiff ℝ 2 (lift22 p)→
      (∀z∈ball (0:E₄) (b/2),Δ (lift22 p) z=lift22 f z)→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,
        EqOn W (p∘euclideanPlane) (closedBall 0 (b/8))∧‖W‖≤C*(‖U‖+‖F‖):=
  exists_finiteLocal_doubleRadial_poisson_promotion (radialProj22Left.prod radialProj22Right) lift22_block_contraction
    radialMeridianSection22 radialMeridianSection22_norm radialMeridianSection22_point (by decide) m α hα hα₁ hb hbc

/-- Poisson promotion in the actual 6 double radial chart. -/
theorem exists_finiteLocal_lift6_poisson_promotion (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      UnitWindowDoubleEvenOn p b→UnitWindowDoubleEvenOn f b→
      EqOn U (p∘euclideanPlane) (closedBall 0 b)→
      EqOn F (f∘euclideanPlane) (closedBall 0 b)→
      ContDiff ℝ 2 (lift6 p)→
      (∀z∈ball (0:E₆) (b/2),Δ (lift6 p) z=lift6 f z)→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,
        EqOn W (p∘euclideanPlane) (closedBall 0 (b/8))∧‖W‖≤C*(‖U‖+‖F‖):=
  exists_finiteLocal_doubleRadial_poisson_promotion (radialProj6Left.prod radialProj6Right) lift6_block_contraction
    densityMeridianSection6 densityMeridianSection6_norm densityMeridianSection6_radialPoint (by decide) m α hα hα₁ hb hbc

/-- Poisson promotion in the actual 26 double radial chart. -/
theorem exists_finiteLocal_lift26_poisson_promotion (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(p f:OrbitPlane→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      UnitWindowDoubleEvenOn p b→UnitWindowDoubleEvenOn f b→
      EqOn U (p∘euclideanPlane) (closedBall 0 b)→
      EqOn F (f∘euclideanPlane) (closedBall 0 b)→
      ContDiff ℝ 2 (lift26 p)→
      (∀z∈ball (0:E₈) (b/2),Δ (lift26 p) z=lift26 f z)→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,
        EqOn W (p∘euclideanPlane) (closedBall 0 (b/8))∧‖W‖≤C*(‖U‖+‖F‖):=
  exists_finiteLocal_doubleRadial_poisson_promotion (radialProj26Left.prod radialProj26Right) lift26_block_contraction
    radialMeridianSection26 radialMeridianSection26_norm radialMeridianSection26_point (by decide) m α hα hα₁ hb hbc

/-- Poisson promotion in the actual 3 normal-first single radial chart. -/
theorem exists_finiteLocal_lift3_poisson_promotion (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(t:ℝ)(p f:OrbitPlane→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      UnitWindowSingleEvenOn p t b→UnitWindowSingleEvenOn f t b→
      EqOn U (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)→
      EqOn F (f∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)→
      ContDiff ℝ 2 (lift3 (fun w=>p (w.1,t+w.2)))→
      (∀z∈ball (0:E₃) (b/2),
        Δ (lift3 (fun w=>p (w.1,t+w.2))) z=lift3 (fun w=>f (w.1,t+w.2)) z)→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,
        EqOn W (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) (b/8))∧
          ‖W‖≤C*(‖U‖+‖F‖):=
  exists_finiteLocal_singleRadial_poisson_promotion radialSplit lift3_block_contraction
    staticRegularSection3 staticRegularSection3_norm staticRegularSection3_radialPoint (by decide) m α hα hα₁ hb hbc

/-- Poisson promotion in the actual 4 normal-first single radial chart. -/
theorem exists_finiteLocal_lift4_poisson_promotion (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(t:ℝ)(p f:OrbitPlane→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      UnitWindowSingleEvenOn p t b→UnitWindowSingleEvenOn f t b→
      EqOn U (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)→
      EqOn F (f∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)→
      ContDiff ℝ 2 (lift4 (fun w=>p (w.1,t+w.2)))→
      (∀z∈ball (0:E₄) (b/2),
        Δ (lift4 (fun w=>p (w.1,t+w.2))) z=lift4 (fun w=>f (w.1,t+w.2)) z)→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,
        EqOn W (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) (b/8))∧
          ‖W‖≤C*(‖U‖+‖F‖):=
  exists_finiteLocal_singleRadial_poisson_promotion radialSplit4 lift4_block_contraction
    densityMeridianSection4 densityMeridianSection4_norm densityMeridianSection4_radialPoint (by decide) m α hα hα₁ hb hbc

/-- Poisson promotion in the actual 61 normal-first single radial chart. -/
theorem exists_finiteLocal_lift61_poisson_promotion (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b)(hbc:b≤1/16):
    ∃C≥0,∀(t:ℝ)(p f:OrbitPlane→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      UnitWindowSingleEvenOn p t b→UnitWindowSingleEvenOn f t b→
      EqOn U (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)→
      EqOn F (f∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) b)→
      ContDiff ℝ 2 (lift61 (fun w=>p (w.1,t+w.2)))→
      (∀z∈ball (0:E₇) (b/2),
        Δ (lift61 (fun w=>p (w.1,t+w.2))) z=lift61 (fun w=>f (w.1,t+w.2)) z)→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,
        EqOn W (p∘euclideanPlane) (closedBall (microscopicEuclidean (0,t)) (b/8))∧
          ‖W‖≤C*(‖U‖+‖F‖):=
  exists_finiteLocal_singleRadial_poisson_promotion radialSplit61 lift61_block_contraction
    radialMeridianSection61 radialMeridianSection61_norm radialMeridianSection61_point (by decide) m α hα hα₁ hb hbc

/-- The same fixed-radius step in the recentered chart without a radial
axis. The source and solution are their original planar functions. -/
theorem exists_finiteLocal_planar_poisson_promotion (m:ℕ)(α:ℝ≥0)(hα:0<α)(hα₁:α<1)
    {b:ℝ}(hb:0<b):
    ∃C≥0,∀(p f:E₂→ℝ)(U:BoundedHolder E₂ ℝ (m+1) α)(F:BoundedHolder E₂ ℝ m α),
      EqOn U p (closedBall 0 b)→EqOn F f (closedBall 0 b)→
      ContDiff ℝ 2 p→(∀z∈ball (0:E₂) (b/2),Δ p z=f z)→
      ∃W:BoundedHolder E₂ ℝ (m+2) α,EqOn W p (closedBall 0 (b/8))∧‖W‖≤C*(‖U‖+‖F‖):=by
  obtain ⟨C,hC,H⟩:=euclidean_local_strong_poisson_schauder_of_representatives_quantitative
    (n:=2) (m:=m) (by decide) hα hα₁ (show 0<b/4 by positivity) 0
  refine ⟨C,hC,?_⟩
  intro p f U F hU hF hp he
  have hS:closedBall (0:E₂) (5*(b/4)/4)⊆closedBall 0 b:=closedBall_subset_closedBall (by linarith)
  obtain ⟨W,hW,_,hWn⟩:=H p f U F hp (hU.mono hS) (hF.mono hS)
    (by simpa only [show 2*(b/4)=b/2 by ring] using he)
  exact ⟨W,hW.mono (closedBall_subset_ball (by linarith)),hWn⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
