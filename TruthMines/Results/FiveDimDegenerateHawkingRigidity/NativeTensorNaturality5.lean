/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeTensorCovariant5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped BigOperators ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity.TensorPull5

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
lemma partialAlong_prod (e : ι→E) (s : Finset κ) {f : κ→E→ℝ} {x : E}
    (hf : ∀ t∈s,DifferentiableAt ℝ (f t) x) (a : ι) :
    Coordinate.partialAlong e a (fun z=>∏ t∈s,f t z) x=
      ∑ t∈s,(∏ v∈s.erase t,f v x)*Coordinate.partialAlong e a (f t) x := by
  unfold Coordinate.partialAlong
  rw [fderiv_finsetProd hf]
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma partialAlong_lowerWeight (e : ι→E) {J : E→ι→ι→ℝ} {x : E}
    (hJ : ∀ k b,DifferentiableAt ℝ (fun z=>J z k b) x) (a : ι) (i j : κ→ι) :
    Coordinate.partialAlong e a (fun z=>lowerWeight (J z) i j) x=
      ∑ t,omitWeight (J x) i j t*Coordinate.partialAlong e a (fun z=>J z (j t) (i t)) x := by
  unfold lowerWeight omitWeight
  exact partialAlong_prod e Finset.univ (fun t _=>hJ (j t) (i t)) a

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma partialAlong_vectorPush (e : ι→E) {J : E→ι→ι→ℝ} {T : E→ι→(κ→ι)→ℝ}
    {x : E} (hJ : ∀ k b,DifferentiableAt ℝ (fun z=>J z k b) x)
    (hT : ∀ k i,DifferentiableAt ℝ (fun z=>T z k i) x) (a k : ι) (i : κ→ι) :
    Coordinate.partialAlong e a (fun z=>vectorPush (J z) (T z) k i) x=
      ∑ s,(Coordinate.partialAlong e a (fun z=>J z k s) x*T x s i+
        J x k s*Coordinate.partialAlong e a (fun z=>T z s i) x) := by
  unfold vectorPush
  rw [Coordinate.partialAlong_sum e Finset.univ (fun s _=>(hJ k s).fun_mul (hT s i))]
  exact Finset.sum_congr rfl fun j _=>Coordinate.partialAlong_mul e (hJ k j) (hT j i) a

omit [DecidableEq ι] in
lemma partialAlong_lowerPull (e : ι→E) {J : E→ι→ι→ℝ} {T : E→ι→(κ→ι)→ℝ}
    {x : E} (hJ : ∀ k b,DifferentiableAt ℝ (fun z=>J z k b) x)
    (hT : ∀ k i,DifferentiableAt ℝ (fun z=>T z k i) x) (a k : ι) (i : κ→ι) :
    Coordinate.partialAlong e a (fun z=>lowerPull (J z) (T z) k i) x=
      (∑ j,lowerWeight (J x) i j*Coordinate.partialAlong e a (fun z=>T z k j) x)+
      ∑ t,∑ j,omitWeight (J x) i j t*Coordinate.partialAlong e a (fun z=>J z (j t) (i t)) x*T x k j := by
  have hw (j : κ→ι) : DifferentiableAt ℝ (fun z=>lowerWeight (J z) i j) x := by
    unfold lowerWeight
    exact (HasFDerivAt.finsetProd (u:=Finset.univ) (g:=fun t z=>J z (j t) (i t)) (fun t _=>(hJ (j t) (i t)).hasFDerivAt)).differentiableAt
  unfold lowerPull
  rw [Coordinate.partialAlong_sum e Finset.univ (fun j _=>(hw j).fun_mul (hT k j))]
  simp_rw [Coordinate.partialAlong_mul e (hw _) (hT k _) a,partialAlong_lowerWeight e hJ,
    Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun j t=>
    omitWeight (J x) i j t*Coordinate.partialAlong e a (fun z=>J z (j t) (i t)) x*T x k j)]
  ring

/-- The native tensor derivative with a single derivative slot. -/
def coordinateCovariant (e : ι→E) (g : E→Matrix ι ι ℝ)
    (T : E→ι→(κ→ι)→ℝ) (x : E) (a k : ι) (i : κ→ι) : ℝ :=
  covariantSlot (fun s b=>Coordinate.christoffel (Coordinate.partialAlong e) g x s a b)
    (fun s j=>Coordinate.partialAlong e a (fun z=>T z s j) x) (T x) k i

/-- Native Jacobian intertwining for arbitrary-rank mixed tensors
and their full covariant derivatives. The theorem uses the genuine
Levi-Civita Christoffel pullback, not an assumed tensorial bound. -/
theorem coordinateCovariant_pullback
    (e : ι→E) (π : ι→E→L[ℝ] ℝ) (hframe : ∀ u,u=∑ i,π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E→E} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {G : E→Matrix ι ι ℝ} (hG : ∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) V)
    (hs : ∀ y∈V,(G y).IsSymm)
    {g : E→Matrix ι ι ℝ}
    (hpb : ∀ z∈U,g z=(Coordinate.jacobian e π F z).transpose*G (F z)*Coordinate.jacobian e π F z)
    (hdg : ∀ z∈U,(g z).det≠0) (hdG : ∀ y∈V,(G y).det≠0)
    {T T' : E→ι→(κ→ι)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U)
    (hT' : ∀ k i,ContDiffOn ℝ ∞ (fun y=>T' y k i) V)
    (hEq : ∀ z∈U,∀ k i,vectorPush (fun a b=>Coordinate.jacobian e π F z a b) (T z) k i=
      lowerPull (fun a b=>Coordinate.jacobian e π F z a b) (T' (F z)) k i)
    {x : E} (hx : x∈U) (a k : ι) (i : κ→ι) :
    (∑ s,Coordinate.jacobian e π F x k s*coordinateCovariant e g T x a s i)=
      ∑ j,lowerWeight (fun a b=>Coordinate.jacobian e π F x a b) i j*
        (∑ p,Coordinate.jacobian e π F x p a*coordinateCovariant e G T' (F x) p k j) := by
  let J:=fun z a b=>Coordinate.jacobian e π F z a b
  let dJ:=fun k b=>Coordinate.partialAlong e a (fun z=>J z k b) x
  let C:=fun k b=>Coordinate.christoffel (Coordinate.partialAlong e) g x k a b
  let A:=fun k b=>∑ p,J x p a*Coordinate.christoffel (Coordinate.partialAlong e) G (F x) k p b
  let dT:=fun k i=>Coordinate.partialAlong e a (fun z=>T z k i) x
  let dU:=fun k i=>∑ p,J x p a*Coordinate.partialAlong e p (fun y=>T' y k i) (F x)
  have hJsm (k b : ι) := Coordinate.smooth_jacobian_entry e π hu hf k b
  have hJdiff (k b : ι) : DifferentiableAt ℝ (fun z=>J z k b) x :=
    ((hJsm k b).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hTdiff (k : ι) (i : κ→ι) := ((hT k i).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hUdiff (k : ι) (i : κ→ι) : DifferentiableAt ℝ (fun z=>T' (F z) k i) x := (((hT' k i).comp hf hm).contDiffAt
    (hu.mem_nhds hx)).differentiableAt (by simp)
  have hJ : ∀ k b,dJ k b=(∑ s,J x k s*C s b)-(∑ s,A k s*J x s b) := by
    intro k b
    have he := Coordinate.christoffel_pullback e π hframe hu hv hf hm hG hs hpb hx
      (hdg x hx) (hdG (F x) (hm hx)) k a b
    change dJ k b=(∑ s,J x k s*C s b)- ∑ p,∑ s,
      Coordinate.christoffel (Coordinate.partialAlong e) G (F x) k p s*J x p a*J x s b at he
    rw [he]
    congr 1
    unfold A
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _=>Finset.sum_congr rfl fun p _=>by ring
  have hD (k : ι) (i : κ→ι) :
      (∑ s,(dJ k s*T x s i+J x k s*dT s i))=
      (∑ j,lowerWeight (J x) i j*dU k j)+
      ∑ t,∑ j,omitWeight (J x) i j t*dJ (j t) (i t)*T' (F x) k j := by
    have hev : (fun z=>vectorPush (J z) (T z) k i)=ᶠ[𝓝 x]
        fun z=>lowerPull (J z) (T' (F z)) k i := by
      filter_upwards [hu.mem_nhds hx] with z hz
      exact hEq z hz k i
    have he := Coordinate.partialAlong_congr_nhds e hev a
    rw [partialAlong_vectorPush e hJdiff hTdiff,partialAlong_lowerPull e hJdiff hUdiff] at he
    simp_rw [Coordinate.partialAlong_comp e π hframe hu hv hf hm (hT' k _) hx a] at he
    exact he
  have he := covariant_contract_eq (J x) dJ C A (T x) (T' (F x)) dT dU hJ (hEq x hx) hD k i
  change _=∑ j,lowerWeight (J x) i j*(∑ p,J x p a*coordinateCovariant e G T' (F x) p k j)
  rw [show (∑ s,J x k s*coordinateCovariant e g T x a s i)=_ from he]
  refine Finset.sum_congr rfl fun j _=>congrArg (fun z=>lowerWeight (J x) i j*z) ?_
  unfold coordinateCovariant covariantSlot dU A
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  have h₁ : (∑ s,∑ p,J x p a*Coordinate.christoffel (Coordinate.partialAlong e) G (F x) k p s*T' (F x) s j)=
      ∑ p,∑ s,J x p a*(Coordinate.christoffel (Coordinate.partialAlong e) G (F x) k p s*T' (F x) s j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun s _=>by ring
  have h₂ : (∑ t : κ,∑ s,∑ p,J x p a*Coordinate.christoffel (Coordinate.partialAlong e) G (F x) s p (j t)*
      T' (F x) k (Function.update j t s))=
      ∑ p,∑ t : κ,∑ s,J x p a*(Coordinate.christoffel (Coordinate.partialAlong e) G (F x) s p (j t)*
        T' (F x) k (Function.update j t s)) := by
    calc
      _ = ∑ t : κ,∑ p,∑ s,J x p a*Coordinate.christoffel (Coordinate.partialAlong e) G (F x) s p (j t)*T' (F x) k (Function.update j t s) := by
        exact Finset.sum_congr rfl fun t _=>Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _=>Finset.sum_congr rfl fun t _=>Finset.sum_congr rfl fun s _=>by ring
  rw [h₁,h₂]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity.TensorPull5
