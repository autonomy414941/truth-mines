/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonPartialCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differential commutator in the cylindrical Carleman argument

For a smooth positive coordinate density, a vector field corrected
by half its divergence, and a symmetric contravariant principal
tensor, the commutator with the divergence-form scalar operator
has principal tensor the genuine Lie derivative. The leftover
is multiplication by the negative divergence operator applied
to the divergence correction. In particular it contains no
uncontrolled second derivative of the scalar being estimated.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def cylDirection (X : E→E) (f : E→ℝ) (z : E) : ℝ :=
  ∑ i:I, X z i*D i f z

def cylBracket (X Y : E→E) (z : E) : E :=
  fun i=>cylDirection X (fun x=>Y x i) z-cylDirection Y (fun x=>X x i) z

def cylPlainDiv (Y : E→E) (z : E) : ℝ :=
  ∑ i:I,D i (fun x=>Y x i) z

def cylDiv (μ : E→ℝ) (Y : E→E) (z : E) : ℝ :=
  cylPlainDiv Y z+cylDirection Y (fun x=>Real.log (μ x)) z

def cylFlux (J : MetricField) (u : E→ℝ) (z : E) : E :=
  fun i=>∑ j:I,J z i j*D j u z

def cylPrincipalLie (X : E→E) (J : MetricField) (z : E) : Matrix I I ℝ :=
  fun i j=>cylDirection X (fun y=>J y i j) z-
    ∑ k:I,(D k (fun y=>X y i) z*J z k j+J z i k*D k (fun y=>X y j) z)

def cylDivergenceOperator (μ : E→ℝ) (J : MetricField) (u : E→ℝ) : E→ℝ :=
  cylDiv μ (cylFlux J u)

def cylHalfDiv (μ : E→ℝ) (X : E→E) (z : E) : ℝ := (1/2:ℝ)*cylDiv μ X z

def cylSkewDerivative (μ : E→ℝ) (X : E→E) (u : E→ℝ) (z : E) : ℝ :=
  cylDirection X u z+cylHalfDiv μ X z*u z

section Local

variable {U : Set E} (hU : IsOpen U)
include hU

private lemma diff_at {f : E→ℝ} {z : E} (hf : ContDiffOn ℝ ∞ f U) (hz : z∈U) :
    DifferentiableAt ℝ f z := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

lemma cylDirection_smooth {X : E→E} {f : E→ℝ}
    (hX : ∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (cylDirection X f) U :=
  ContDiffOn.sum fun i _=>(hX i).mul (D_smooth hU hf i)

lemma cylFlux_smooth {J : MetricField} {u : E→ℝ}
    (hJ : ∀ i j,ContDiffOn ℝ ∞ (fun z=>J z i j) U) (hu : ContDiffOn ℝ ∞ u U)
    (i : I) :
    ContDiffOn ℝ ∞ (fun z=>cylFlux J u z i) U :=
  ContDiffOn.sum fun j _=>(hJ i j).mul (D_smooth hU hu j)

private lemma D_mul_local {f g:E→ℝ} (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    {z:E} (hz:z∈U) (i:I) :
    D i (fun y=>f y*g y) z=D i f z*g z+f z*D i g z :=
  Coordinate.partialAlong_mul e (diff_at hU hf hz) (diff_at hU hg hz) i

private lemma D_add_local {f g:E→ℝ} (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    {z:E} (hz:z∈U) (i:I) :
    D i (fun y=>f y+g y) z=D i f z+D i g z :=
  Coordinate.partialAlong_add e (diff_at hU hf hz) (diff_at hU hg hz) i

private lemma D_sub_local {f g:E→ℝ} (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    {z:E} (hz:z∈U) (i:I) :
    D i (fun y=>f y-g y) z=D i f z-D i g z :=
  Coordinate.partialAlong_sub e (diff_at hU hf hz) (diff_at hU hg hz) i

private lemma D_sum_local {ι:Type*} [Fintype ι] {f:ι→E→ℝ}
    (hf:∀ j,ContDiffOn ℝ ∞ (f j) U) {z:E} (hz:z∈U) (i:I) :
    D i (fun y=>∑ j,f j y) z=∑ j,D i (f j) z :=
  Coordinate.partialAlong_sum e Finset.univ (fun j _=>diff_at hU (hf j) hz) i

lemma D_cylDirection {X:E→E} {f:E→ℝ}
    (hX:∀ j,ContDiffOn ℝ ∞ (fun z=>X z j) U) (hf:ContDiffOn ℝ ∞ f U)
    {z:E} (hz:z∈U) (i:I) :
    D i (cylDirection X f) z=
      ∑ j:I,(D i (fun y=>X y j) z*D j f z+X z j*D i (D j f) z) := by
  unfold cylDirection
  rw [D_sum_local hU (fun j=>(hX j).mul (D_smooth hU hf j)) hz]
  simp_rw [D_mul_local hU (hX _) (D_smooth hU hf _) hz]

lemma cylDirection_add {X:E→E} {f g:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U) {z:E} (hz:z∈U) :
    cylDirection X (fun y=>f y+g y) z=cylDirection X f z+cylDirection X g z := by
  simp only [cylDirection,D_add_local hU hf hg hz,mul_add,Finset.sum_add_distrib]

lemma cylDirection_sub {X:E→E} {f g:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U) {z:E} (hz:z∈U) :
    cylDirection X (fun y=>f y-g y) z=cylDirection X f z-cylDirection X g z := by
  simp only [cylDirection,D_sub_local hU hf hg hz,mul_sub,Finset.sum_sub_distrib]

lemma cylDirection_mul {X:E→E} {f g:E→ℝ}
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U) {z:E} (hz:z∈U) :
    cylDirection X (fun y=>f y*g y) z=cylDirection X f z*g z+f z*cylDirection X g z := by
  simp only [cylDirection,D_mul_local hU hf hg hz,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun _ _=>by ring
  · exact Finset.sum_congr rfl fun _ _=>by ring

theorem cylDirection_bracket {X Y:E→E} {f:E→ℝ}
    (hX:∀ j,ContDiffOn ℝ ∞ (fun z=>X z j) U)
    (hY:∀ j,ContDiffOn ℝ ∞ (fun z=>Y z j) U)
    (hf:ContDiffOn ℝ ∞ f U) {z:E} (hz:z∈U) :
    cylDirection X (cylDirection Y f) z-cylDirection Y (cylDirection X f) z=
      cylDirection (cylBracket X Y) f z := by
  have h2 : (∑ i:I,∑ j:I,X z i*(Y z j*D i (D j f) z))=
      ∑ i:I,∑ j:I,Y z i*(X z j*D i (D j f) z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    rw [D_commute hU hf hz j i]
    ring
  unfold cylDirection cylBracket
  change (∑ i:I,X z i*D i (cylDirection Y f) z)-
    (∑ i:I,Y z i*D i (cylDirection X f) z)=_
  simp only [D_cylDirection hU hX hf hz,D_cylDirection hU hY hf hz,
    Finset.mul_sum,mul_add,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [h2]
  have hxy : (∑ i:I,∑ j:I,X z i*(D i (fun y=>Y y j) z*D j f z))=
      ∑ j:I,∑ i:I,X z i*D i (fun y=>Y y j) z*D j f z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
  have hyx : (∑ i:I,∑ j:I,Y z i*(D i (fun y=>X y j) z*D j f z))=
      ∑ j:I,∑ i:I,Y z i*D i (fun y=>X y j) z*D j f z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
  rw [hxy,hyx]
  simp only [cylDirection,Finset.sum_mul]
  ring

lemma cylPlainDiv_bracket {X Y:E→E}
    (hX:∀ j,ContDiffOn ℝ ∞ (fun z=>X z j) U)
    (hY:∀ j,ContDiffOn ℝ ∞ (fun z=>Y z j) U) {z:E} (hz:z∈U) :
    cylPlainDiv (cylBracket X Y) z=
      cylDirection X (cylPlainDiv Y) z-cylDirection Y (cylPlainDiv X) z := by
  unfold cylPlainDiv cylBracket
  simp_rw [D_sub_local hU (cylDirection_smooth hU hX (hY _))
    (cylDirection_smooth hU hY (hX _)) hz,
    D_cylDirection hU hX (hY _) hz,D_cylDirection hU hY (hX _) hz]
  have hcross : (∑ i:I,∑ j:I,D i (fun y=>X y j) z*D j (fun y=>Y y i) z)=
      ∑ i:I,∑ j:I,D i (fun y=>Y y j) z*D j (fun y=>X y i) z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>mul_comm _ _
  unfold cylDirection
  simp only [D_sum_local hU (fun j=>D_smooth hU (hY j) j) hz,
    D_sum_local hU (fun j=>D_smooth hU (hX j) j) hz,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [hcross]
  have hxy : (∑ i:I,∑ j:I,X z j*D i (D j (fun y=>Y y i)) z)=
      ∑ j:I,∑ i:I,X z j*D j (D i (fun y=>Y y i)) z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by rw [D_commute hU (hY _) hz]
  have hyx : (∑ i:I,∑ j:I,Y z j*D i (D j (fun y=>X y i)) z)=
      ∑ j:I,∑ i:I,Y z j*D j (D i (fun y=>X y i)) z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by rw [D_commute hU (hX _) hz]
  rw [hxy,hyx]
  ring

/-- The density-corrected divergence is the actual weighted
coordinate divergence on a positive smooth density. -/
theorem cylDiv_eq {μ:E→ℝ} {Y:E→E}
    (hμ:ContDiffOn ℝ ∞ μ U) (hpos:∀ z∈U,0<μ z)
    (hY:∀ j,ContDiffOn ℝ ∞ (fun z=>Y z j) U) {z:E} (hz:z∈U) :
    cylDiv μ Y z=(μ z)⁻¹*∑ i:I,D i (fun y=>μ y*Y y i) z := by
  unfold cylDiv cylDirection cylPlainDiv
  have hd (i:I) : D i (fun y=>Real.log (μ y)) z=(μ z)⁻¹*D i μ z := by
    unfold D Coordinate.partialAlong
    rw [(diff_at hU hμ hz).hasFDerivAt.log (hpos z hz).ne' |>.fderiv]
    rfl
  simp only [hd,D_mul_local hU hμ (hY _) hz,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  have hA (i:I) : (μ z)⁻¹*(μ z*D i (fun y=>Y y i) z)=D i (fun y=>Y y i) z := by
    field_simp [(hpos z hz).ne']
  simp_rw [hA]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _=>by ring

theorem cylDiv_bracket {μ:E→ℝ} {X Y:E→E}
    (hμ:ContDiffOn ℝ ∞ μ U) (hpos:∀ z∈U,0<μ z)
    (hX:∀ j,ContDiffOn ℝ ∞ (fun z=>X z j) U)
    (hY:∀ j,ContDiffOn ℝ ∞ (fun z=>Y z j) U) {z:E} (hz:z∈U) :
    cylDiv μ (cylBracket X Y) z=
      cylDirection X (cylDiv μ Y) z-cylDirection Y (cylDiv μ X) z := by
  have hl : ContDiffOn ℝ ∞ (fun z=>Real.log (μ z)) U := hμ.log fun z hz=>(hpos z hz).ne'
  have hXdiv : ContDiffOn ℝ ∞ (cylPlainDiv X) U :=
    ContDiffOn.sum fun i _=>D_smooth hU (hX i) i
  have hYdiv : ContDiffOn ℝ ∞ (cylPlainDiv Y) U :=
    ContDiffOn.sum fun i _=>D_smooth hU (hY i) i
  unfold cylDiv
  rw [cylPlainDiv_bracket hU hX hY hz,←cylDirection_bracket hU hX hY hl hz]
  rw [cylDirection_add hU hYdiv (cylDirection_smooth hU hY hl) hz,
    cylDirection_add hU hXdiv (cylDirection_smooth hU hX hl) hz]
  ring

lemma cylDiv_smooth {μ:E→ℝ} {Y:E→E}
    (hμ:ContDiffOn ℝ ∞ μ U) (hpos:∀ z∈U,0<μ z)
    (hY:∀ j,ContDiffOn ℝ ∞ (fun z=>Y z j) U) :
    ContDiffOn ℝ ∞ (cylDiv μ Y) U :=
  (ContDiffOn.sum fun i _=>D_smooth hU (hY i) i).add
    (cylDirection_smooth hU hY (hμ.log fun z hz=>(hpos z hz).ne'))

lemma cylDiv_congr {μ:E→ℝ} {X Y:E→E} (h:∀ z∈U,X z=Y z)
    {z:E} (hz:z∈U) : cylDiv μ X z=cylDiv μ Y z := by
  have he (i:I) : D i (fun y=>X y i) z=D i (fun y=>Y y i) z := by
    apply D_congr_nhds _ i
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [h y hy]
  simp only [cylDiv,cylPlainDiv,he,cylDirection,h z hz]

lemma cylDiv_add {μ:E→ℝ} {X Y:E→E}
    (hX:∀ j,ContDiffOn ℝ ∞ (fun z=>X z j) U)
    (hY:∀ j,ContDiffOn ℝ ∞ (fun z=>Y z j) U) {z:E} (hz:z∈U) :
    cylDiv μ (fun y=>X y+Y y) z=cylDiv μ X z+cylDiv μ Y z := by
  simp only [cylDiv,cylPlainDiv,cylDirection,Pi.add_apply,
    D_add_local hU (hX _) (hY _) hz,add_mul,Finset.sum_add_distrib]
  ring

lemma cylDiv_smul {μ:E→ℝ} {X:E→E} {f:E→ℝ}
    (hX:∀ j,ContDiffOn ℝ ∞ (fun z=>X z j) U)
    (hf:ContDiffOn ℝ ∞ f U) {z:E} (hz:z∈U) :
    cylDiv μ (fun y=>f y • X y) z=f z*cylDiv μ X z+cylDirection X f z := by
  simp only [cylDiv,cylPlainDiv,cylDirection,Pi.smul_apply,smul_eq_mul,
    D_mul_local hU hf (hX _) hz,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  have h1 : (∑ i:I,D i f z * X z i) = ∑ i:I,X z i*D i f z :=
    Finset.sum_congr rfl fun _ _=>mul_comm _ _
  have h2 : (∑ i:I,f z*X z i*D i (fun y=>Real.log (μ y)) z)=
      ∑ i:I,f z*(X z i*D i (fun y=>Real.log (μ y)) z) :=
    Finset.sum_congr rfl fun _ _=>by ring
  rw [h1,h2]
  ring

lemma cylPrincipalLie_smooth {X:E→E} {J:MetricField}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) U)
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun z=>J z i j) U) (i j:I) :
    ContDiffOn ℝ ∞ (fun z=>cylPrincipalLie X J z i j) U :=
  (cylDirection_smooth hU hX (hJ i j)).sub (ContDiffOn.sum fun k _=>
    ((D_smooth hU (hX i) k).mul (hJ k j)).add ((hJ i k).mul (D_smooth hU (hX j) k)))

/-- Actual Lie differentiation of the contravariant principal
tensor in the flux. The Hessian terms cancel pairwise using mixed
partial symmetry; no second derivative norm is required. -/
theorem cylFlux_bracket {X:E→E} {J:MetricField} {u:E→ℝ}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) U)
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun z=>J z i j) U) (hu:ContDiffOn ℝ ∞ u U)
    {z:E} (hz:z∈U) :
    cylBracket X (cylFlux J u) z=
      cylFlux (cylPrincipalLie X J) u z+cylFlux J (cylDirection X u) z := by
  funext i
  change cylDirection X (fun y=>cylFlux J u y i) z-
    cylDirection (cylFlux J u) (fun y=>X y i) z=
    (∑ j:I,cylPrincipalLie X J z i j*D j u z)+
      ∑ j:I,J z i j*D j (cylDirection X u) z
  simp_rw [D_cylDirection hU hX hu hz]
  unfold cylDirection cylFlux cylPrincipalLie
  simp only [D_sum_local hU (fun j=>(hJ i j).mul (D_smooth hU hu j)) hz,
    D_mul_local hU (hJ i _) (D_smooth hU hu _) hz,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,
    mul_add,add_mul,sub_mul]
  have h₁ :
      (∑ k:I,∑ j:I,X z k*(D k (fun y=>J y i j) z*D j u z))=
      ∑ j:I,∑ k:I,X z k*D k (fun y=>J y i j) z*D j u z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
  have h₂ :
      (∑ k:I,∑ j:I,X z k*(J z i j*D k (D j u) z))=
      ∑ j:I,∑ k:I,J z i j*(X z k*D j (D k u) z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>?_
    rw [D_commute hU hu hz]
    ring
  have h₃ :
      (∑ k:I,∑ j:I,J z k j*D j u z*D k (fun y=>X y i) z)=
      ∑ j:I,∑ k:I,D k (fun y=>X y i) z*J z k j*D j u z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
  have h₄ :
      (∑ j:I,∑ k:I,J z i k*D k (fun y=>X y j) z*D j u z)=
      ∑ j:I,∑ k:I,J z i j*(D j (fun y=>X y k) z*D k u z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
  rw [h₁,h₂,h₃,h₄]
  simp only [cylDirection,Finset.sum_mul]
  ring

lemma cylDivergenceOperator_add {μ:E→ℝ} {J:MetricField} {f g:E→ℝ}
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun z=>J z i j) U)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    {z:E} (hz:z∈U) :
    cylDivergenceOperator μ J (fun y=>f y+g y) z=
      cylDivergenceOperator μ J f z+cylDivergenceOperator μ J g z := by
  unfold cylDivergenceOperator
  rw [cylDiv_congr hU (Y:=fun y=>cylFlux J f y+cylFlux J g y) _ hz,
    cylDiv_add hU (cylFlux_smooth hU hJ hf) (cylFlux_smooth hU hJ hg) hz]
  intro y hy
  funext i
  simp only [cylFlux,D_add_local hU hf hg hy,mul_add,Finset.sum_add_distrib,Pi.add_apply]

lemma cylDivergenceOperator_mul {μ:E→ℝ} {J:MetricField} {f g:E→ℝ}
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun z=>J z i j) U)
    (hs:∀ z∈U,(J z).IsSymm)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    {z:E} (hz:z∈U) :
    cylDivergenceOperator μ J (fun y=>f y*g y) z=
      f z*cylDivergenceOperator μ J g z+g z*cylDivergenceOperator μ J f z+
        2*cylDirection (cylFlux J g) f z := by
  have hF : ∀ y∈U,cylFlux J (fun w=>f w*g w) y=
      f y • cylFlux J g y+g y • cylFlux J f y := by
    intro y hy
    funext i
    simp only [cylFlux,D_mul_local hU hf hg hy,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    rw [add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _=>by ring
  have hF1 : ∀ i:I, ContDiffOn ℝ ∞ (fun y=>(f y • cylFlux J g y) i) U := by
    intro i
    exact hf.mul (cylFlux_smooth hU hJ hg i)
  have hF2 : ∀ i:I, ContDiffOn ℝ ∞ (fun y=>(g y • cylFlux J f y) i) U := by
    intro i
    exact hg.mul (cylFlux_smooth hU hJ hf i)
  unfold cylDivergenceOperator
  rw [cylDiv_congr hU hF hz,
    cylDiv_add hU (X:=fun y=>f y • cylFlux J g y) (Y:=fun y=>g y • cylFlux J f y) hF1 hF2 hz,
    cylDiv_smul hU (cylFlux_smooth hU hJ hg) hf hz,
    cylDiv_smul hU (cylFlux_smooth hU hJ hf) hg hz]
  have hcross : cylDirection (cylFlux J f) g z=cylDirection (cylFlux J g) f z := by
    unfold cylDirection cylFlux
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
    rw [show J z j i=J z i j from congrFun (congrFun (hs z hz) i) j]
    ring
  rw [hcross]
  ring

/-- In the real differential operator commutator, the complete
correction to the divergence-form Lie-principal term is a scalar
potential. This is the exact formula needed for the variable
coefficient error in the subsonic wave estimate. -/
theorem cylSkewDerivative_commutator {μ:E→ℝ} {X:E→E} {J:MetricField} {u:E→ℝ}
    (hμ:ContDiffOn ℝ ∞ μ U) (hpos:∀ z∈U,0<μ z)
    (hX:∀ i,ContDiffOn ℝ ∞ (fun z=>X z i) U)
    (hJ:∀ i j,ContDiffOn ℝ ∞ (fun z=>J z i j) U)
    (hs:∀ z∈U,(J z).IsSymm) (hu:ContDiffOn ℝ ∞ u U)
    {z:E} (hz:z∈U) :
    cylSkewDerivative μ X (cylDivergenceOperator μ J u) z-
      cylDivergenceOperator μ J (cylSkewDerivative μ X u) z=
      cylDivergenceOperator μ (cylPrincipalLie X J) u z-
        u z*cylDivergenceOperator μ J (cylHalfDiv μ X) z := by
  let q:=cylHalfDiv μ X
  have hq : ContDiffOn ℝ ∞ q U :=
    contDiffOn_const.mul (cylDiv_smooth hU hμ hpos hX)
  have hXu := cylDirection_smooth hU hX hu
  have hflux := cylFlux_smooth hU hJ hu
  have hdiv := cylDiv_bracket hU hμ hpos hX hflux hz
  rw [cylDiv_congr hU (fun y hy=>cylFlux_bracket hU hX hJ hu hy) hz,
    cylDiv_add hU (cylFlux_smooth hU (cylPrincipalLie_smooth hU hX hJ) hu)
      (cylFlux_smooth hU hJ hXu) hz] at hdiv
  have hqD : cylDirection (cylFlux J u) (cylDiv μ X) z=
      2*cylDirection (cylFlux J u) q z := by
    have he : cylDiv μ X = fun y=>2*q y := funext fun y=>by unfold q cylHalfDiv; ring
    have h := cylDirection_mul hU (X:=cylFlux J u)
      (f:=fun _=>2) (g:=q) contDiffOn_const hq hz
    rw [he,h]
    unfold cylDirection
    have hzero (i:I) : D i (fun _=> (2:ℝ)) z=0 :=
      D_const_on_open hU (fun _ _=>rfl) hz i
    simp [hzero]
  change cylDirection X (cylDivergenceOperator μ J u) z+q z*cylDivergenceOperator μ J u z-
      cylDivergenceOperator μ J (fun y=>cylDirection X u y+q y*u y) z=_
  rw [cylDivergenceOperator_add hU hJ hXu (hq.mul hu) hz,
    cylDivergenceOperator_mul hU hJ hs hq hu hz]
  unfold cylDivergenceOperator at *
  rw [hqD] at hdiv
  linarith


end Local
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

