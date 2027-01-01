/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCylTestOperators

/-!
# The real weighted bilinear pairing of the compact test domain

The test domain is invariant under all differential operators here.
Its actual weighted integral defines a bilinear pairing and a
nonnegative square. No claim about domains of adjoints on a
completed space is required. The symmetric/skew calculation is
performed as a genuine bilinear identity.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma cylPair_add_left {P:ℝ} {μ:E→ℝ} (hμ:CylCoeff P μ)
    {f g h:E→ℝ} (hf:CylTest P f) (hg:CylTest P g) (hh:CylTest P h) :
    cylPair P μ (fun z=>f z+g z) h=cylPair P μ f h+cylPair P μ g h := by
  unfold cylPair
  have he:(fun z=>μ z*(f z+g z)*h z)=
      (fun z=>μ z*f z*h z+μ z*g z*h z) := by funext z;ring
  rw [he,cylIntegral_add ((hf.coeff_mul hμ).mul_coeff hh.coeff)
    ((hg.coeff_mul hμ).mul_coeff hh.coeff)]

lemma cylPair_const_mul_left (P:ℝ) (μ f g:E→ℝ) (a:ℝ) :
    cylPair P μ (fun z=>a*f z) g=a*cylPair P μ f g := by
  unfold cylPair
  have he:(fun z=>μ z*(a*f z)*g z)=(fun z=>a*(μ z*f z*g z)) := by funext z;ring
  rw [he,cylIntegral_const_mul]

def cylWeightedPair {P:ℝ} (μ:E→ℝ) (hμ:CylCoeff P μ) :
    CylTestFn P→ₗ[ℝ] CylTestFn P→ₗ[ℝ] ℝ where
  toFun f :=
    { toFun:=fun g=>cylPair P μ f g
      map_add':=fun g h=>by
        change cylPair P μ f (fun z=>g z+h z)=cylPair P μ f g+cylPair P μ f h
        rw [cylPair_symm P μ f, cylPair_add_left hμ (cylTestFn_property g) (cylTestFn_property h)
          (cylTestFn_property f),cylPair_symm P μ g f,cylPair_symm P μ h f]
      map_smul':=fun a g=>by
        change cylPair P μ f (fun z=>a*g z)=a*cylPair P μ f g
        rw [cylPair_symm P μ f,cylPair_const_mul_left,cylPair_symm P μ g f] }
  map_add' f g:=by
    apply LinearMap.ext
    intro h
    change cylPair P μ (fun z=>f z+g z) h=cylPair P μ f h+cylPair P μ g h
    exact cylPair_add_left hμ (cylTestFn_property f) (cylTestFn_property g) (cylTestFn_property h)
  map_smul' a f:=by
    apply LinearMap.ext
    intro h
    change cylPair P μ (fun z=>a*f z) h=a*cylPair P μ f h
    exact cylPair_const_mul_left P μ f h a

lemma cylWeightedPair_symm {P:ℝ} (μ:E→ℝ) (hμ:CylCoeff P μ) (f g:CylTestFn P) :
    cylWeightedPair μ hμ f g=cylWeightedPair μ hμ g f :=
  cylPair_symm P μ f g

lemma cylWeightedPair_self_nonneg {P:ℝ} (μ:E→ℝ) (hμ:CylCoeff P μ)
    (hpos:∀ z,0≤μ z) (f:CylTestFn P) :
    0≤cylWeightedPair μ hμ f f := by
  change 0≤cylIntegral P (fun z=>μ z*f z*f z)
  unfold cylIntegral
  apply integral_nonneg
  intro z
  change 0≤μ (embed4 z.1 z.2)*f (embed4 z.1 z.2)*f (embed4 z.1 z.2)
  rw [mul_assoc,←sq]
  exact mul_nonneg (hpos _) (sq_nonneg _)

lemma cylWeightedPair_mul_symm {P:ℝ} (μ:E→ℝ) (hμ:CylCoeff P μ)
    (a:E→ℝ) (ha:CylCoeff P a) (f g:CylTestFn P) :
    cylWeightedPair μ hμ (cylMultiplicationEnd a ha f) g=
      cylWeightedPair μ hμ f (cylMultiplicationEnd a ha g) := by
  change cylIntegral P (fun z=>μ z*(a z*f z)*g z)=
    cylIntegral P (fun z=>μ z*f z*(a z*g z))
  congr 1;funext z;ring

lemma cylWeightedPair_skew {P:ℝ} (hP:0<P) (μ:E→ℝ) (hμ:CylCoeff P μ)
    (hpos:∀ z,0<μ z) (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (f g:CylTestFn P) :
    cylWeightedPair μ hμ (cylSkewEnd μ hμ hpos X hX f) g=
      -cylWeightedPair μ hμ f (cylSkewEnd μ hμ hpos X hX g) :=
  eq_neg_of_add_eq_zero_left
    (cylSkewDerivative_pair hP hμ hpos hX (cylTestFn_property f) (cylTestFn_property g))

lemma cylWeightedPair_divergence_symm {P:ℝ} (hP:0<P) (μ:E→ℝ) (hμ:CylCoeff P μ)
    (hpos:∀ z,0<μ z) (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hs:∀ z,(J z).IsSymm) (f g:CylTestFn P) :
    cylWeightedPair μ hμ (cylDivergenceEnd μ hμ hpos J hJ f) g=
      cylWeightedPair μ hμ f (cylDivergenceEnd μ hμ hpos J hJ g) :=
  cylDivergenceOperator_pair hP hμ hpos hJ hs (cylTestFn_property f) (cylTestFn_property g)

/-- Square expansion for a genuine symmetric and skew pair on an
arbitrary algebraic real bilinear pairing. -/
lemma bilinear_commutator_square {F:Type*} [AddCommGroup F] [Module ℝ F]
    (B:F→ₗ[ℝ] F→ₗ[ℝ] ℝ) (hB:∀ f g,B f g=B g f)
    (S A:Module.End ℝ F) (hS:∀ f g,B (S f) g=B f (S g))
    (hA:∀ f g,B (A f) g= -B f (A g)) (u:F) :
    B ((S+A) u) ((S+A) u)=B (S u) (S u)+B (A u) (A u)+B ((S*A-A*S) u) u := by
  simp only [LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,map_add,map_sub]
  rw [hS (A u) u,hA (S u) u,hB (A u) (S u)]
  ring

/-- The exact symmetric and skew pieces used in the logarithmic
conjugation, and the full norm-decomposition identity. -/
theorem cylCarleman_square_identity {P:ℝ} (hP:0<P)
    (μ:E→ℝ) (hμ:CylCoeff P μ) (hpos:∀ z,0<μ z)
    (X:E→E) (hX:∀ i,CylCoeff P (fun z=>X z i))
    (J:MetricField) (hJ:∀ i j,CylCoeff P (fun z=>J z i j))
    (hs:∀ z,(J z).IsSymm)
    (a:E→ℝ) (ha:CylCoeff P a) (u:CylTestFn P) :
    let B:=cylWeightedPair μ hμ
    let Dm:=cylSkewEnd μ hμ hpos X hX
    let H:=cylDivergenceEnd μ hμ hpos J hJ
    let A0:=cylMultiplicationEnd a ha
    let A1:=cylMultiplicationEnd (cylDirection X a) (ha.direction hX)
    let S:=Dm^2+H+A0^2
    let T:= -2*A0*Dm-A1
    B ((S+T) u) ((S+T) u)=B (S u) (S u)+B (T u) (T u)+B ((S*T-T*S) u) u := by
  intro B Dm H A0 A1 S T
  have hD (f g:CylTestFn P):B (Dm f) g= -B f (Dm g) :=
    cylWeightedPair_skew hP μ hμ hpos X hX f g
  have hH (f g:CylTestFn P):B (H f) g=B f (H g) :=
    cylWeightedPair_divergence_symm hP μ hμ hpos J hJ hs f g
  have hA0 (f g:CylTestFn P):B (A0 f) g=B f (A0 g) :=
    cylWeightedPair_mul_symm μ hμ a ha f g
  have hA1 (f g:CylTestFn P):B (A1 f) g=B f (A1 g) :=
    cylWeightedPair_mul_symm μ hμ (cylDirection X a) (ha.direction hX) f g
  have hS (f g:CylTestFn P):B (S f) g=B f (S g) := by
    dsimp only [S]
    simp only [pow_two,LinearMap.add_apply,Module.End.mul_apply,map_add]
    rw [hD,hD,hH,hA0,hA0,neg_neg]
  have hcomm : Dm*A0=A0*Dm+A1:=cylSkewEnd_mul μ hμ hpos X hX a ha
  have hT (f g:CylTestFn P):B (T f) g= -B f (T g) := by
    have he:Dm (A0 g)=A0 (Dm g)+A1 g := by
      have h:=congrArg (fun L:Module.End ℝ (CylTestFn P)=>L g) hcomm
      exact h
    have hmul (x:CylTestFn P):T x=(-2:ℝ) • A0 (Dm x)-A1 x := by
      dsimp only [T]
      simp [Module.End.mul_apply,neg_smul]
      calc
        -(2 • A0 (Dm x))= -((2:ℝ) • A0 (Dm x)) := by rw [two_nsmul,two_smul]
        _=(-2:ℝ) • A0 (Dm x) := (neg_smul (2:ℝ) _).symm
    rw [hmul,hmul]
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [hA0,hD,he,map_add,hA1]
    ring
  exact bilinear_commutator_square B (cylWeightedPair_symm μ hμ) S T hS hT u

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
