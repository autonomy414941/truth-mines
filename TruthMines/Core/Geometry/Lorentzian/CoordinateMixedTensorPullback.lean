/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.Ring

/-!
# Coordinate pullback of mixed tensors and covariant derivatives

For one contravariant and any finite collection of covariant indices,
the genuine coordinate Jacobian intertwines the tensor and its full
Levi-Civita covariant derivative. The finite contraction algebra and
the local differentiation argument are shared by the four- and
five-dimensional horizon rigidity packages. The proof is extracted
from the existing MIT five-dimensional construction.
-/

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped BigOperators ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

section LowerSlots

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Lower-index tensor pullback coefficient; the upper output index
is transported separately by the actual coordinate Jacobian. -/
def lowerWeight (J : ι→ι→ℝ) (i j : κ→ι) : ℝ := ∏ t, J (j t) (i t)

def omitWeight (J : ι→ι→ℝ) (i j : κ→ι) (t : κ) : ℝ :=
  ∏ v ∈ Finset.univ.erase t,J (j v) (i v)

omit [Fintype ι] [DecidableEq ι] in
lemma lowerWeight_update_right (J : ι→ι→ℝ) (i j : κ→ι) (t : κ) (s : ι) :
    lowerWeight J i (Function.update j t s)=J s (i t)*omitWeight J i j t := by
  unfold lowerWeight omitWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun v hv=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

omit [Fintype ι] [DecidableEq ι] in
lemma lowerWeight_update_left (J : ι→ι→ℝ) (i j : κ→ι) (t : κ) (s : ι) :
    lowerWeight J (Function.update i t s) j=J (j t) s*omitWeight J i j t := by
  unfold lowerWeight omitWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun v hv=>by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

omit [Fintype ι] [DecidableEq ι] in
/-- Exchanging the distinguished lower slot and one summation index
is an involutive reindexing. This avoids any dimension-dependent
expansion of the tensor covariant derivative. -/
def exchangeSlot (t : κ) : ((κ→ι)×ι) ≃ ((κ→ι)×ι) where
  toFun p := (Function.update p.1 t p.2,p.1 t)
  invFun p := (Function.update p.1 t p.2,p.1 t)
  left_inv p := by
    apply Prod.ext
    · funext v
      by_cases hv : v=t
      · subst v; simp
      · simp [Function.update_of_ne hv]
    · simp
  right_inv p := by
    apply Prod.ext
    · funext v
      by_cases hv : v=t
      · subst v; simp
      · simp [Function.update_of_ne hv]
    · simp

omit [DecidableEq ι] in
lemma lowerWeight_slot_exchange (J : ι→ι→ℝ) (i : κ→ι) (T : (κ→ι)→ℝ)
    (A : ι→ι→ℝ) (t : κ) :
    (∑ j,∑ s,omitWeight J i j t*J s (i t)*A (j t) s*T j)=
      ∑ j, lowerWeight J i j*(∑ s,A s (j t)*T (Function.update j t s)) := by
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (exchangeSlot t)
  intro p
  rcases p with ⟨j,s⟩
  change omitWeight J i j t*J s (i t)*A (j t) s*T j=
    lowerWeight J i (Function.update j t s)*
      (A (j t) (Function.update j t s t)*T (Function.update (Function.update j t s) t (j t)))
  rw [lowerWeight_update_right,Function.update_self]
  have hj : Function.update (Function.update j t s) t (j t)=j := by
    funext v; by_cases hv : v=t
    · subst v; simp
    · simp [Function.update_of_ne hv]
  rw [hj]
  ring

omit [DecidableEq ι] in
lemma lowerWeight_slot_source (J : ι→ι→ℝ) (i : κ→ι) (T : (κ→ι)→ℝ)
    (A : ι→ι→ℝ) (t : κ) :
    (∑ j,∑ s,omitWeight J i j t*J (j t) s*A s (i t)*T j)=
      ∑ s,A s (i t)*(∑ j,lowerWeight J (Function.update i t s) j*T j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _=>?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [lowerWeight_update_left]; ring

end LowerSlots

section CovariantSlots

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def vectorPush (J : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) : ℝ :=
  ∑ s,J k s*T s i

def lowerPull (J : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) : ℝ :=
  ∑ j,lowerWeight J i j*T k j

/-- One covariant differentiation of a rank (1,|κ|) tensor at a point. -/
def covariantSlot (C : ι→ι→ℝ) (dT T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) : ℝ :=
  dT k i+(∑ s,C k s*T s i)-
    ∑ t : κ,∑ s,C s (i t)*T k (Function.update i t s)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma source_connection_upper
    (J dJ C A : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ)
    (hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b))
    (k : ι) (i : κ→ι) :
    (∑ s,J k s*(∑ b,C s b*T b i))=
      (∑ b,dJ k b*T b i)+(∑ s,A k s*vectorPush J T s i) := by
  unfold vectorPush
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun s b=>J k s*(C s b*T b i)),
    Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun s b=>A k s*(J s b*T b i))]
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [hJ,sub_mul,Finset.sum_mul,Finset.sum_mul]
  have he₁ : (∑ s,J k s*(C s b*T b i))=∑ s,J k s*C s b*T b i :=
    Finset.sum_congr rfl fun s _=>by ring
  have he₂ : (∑ s,A k s*(J s b*T b i))=∑ s,A k s*J s b*T b i :=
    Finset.sum_congr rfl fun s _=>by ring
  rw [he₁,he₂]
  ring

omit [DecidableEq ι] in
lemma source_connection_lower
    (J C : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) :
    (∑ s,J k s*(∑ t : κ,∑ b,C b (i t)*T s (Function.update i t b)))=
      ∑ t : κ,∑ b,C b (i t)*vectorPush J T k (Function.update i t b) := by
  unfold vectorPush
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _=>?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _=>?_
  exact Finset.sum_congr rfl fun s _=>by ring

omit [DecidableEq ι] in
lemma source_covariant_contract
    (J dJ C A : ι→ι→ℝ) (T dT : ι→(κ→ι)→ℝ)
    (hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b))
    (k : ι) (i : κ→ι) :
    (∑ s,J k s*covariantSlot C dT T s i)=
      (∑ s,(dJ k s*T s i+J k s*dT s i))+
      (∑ s,A k s*vectorPush J T s i)-
      ∑ t : κ,∑ b,C b (i t)*vectorPush J T k (Function.update i t b) := by
  unfold covariantSlot
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [source_connection_upper J dJ C A T hJ,source_connection_lower J C T]
  ring

omit [DecidableEq ι] in
lemma target_connection_upper
    (J A : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ) (k : ι) (i : κ→ι) :
    (∑ s,A k s*lowerPull J T s i)=
      ∑ j,lowerWeight J i j*(∑ s,A k s*T s j) := by
  unfold lowerPull
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun s _=>by ring

omit [DecidableEq ι] in
lemma derivative_weight_terms
    (J dJ C A : ι→ι→ℝ) (T : ι→(κ→ι)→ℝ)
    (hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b))
    (k : ι) (i : κ→ι) (t : κ) :
    (∑ j,omitWeight J i j t*dJ (j t) (i t)*T k j)=
      (∑ s,C s (i t)*lowerPull J T k (Function.update i t s))-
      ∑ j,lowerWeight J i j*(∑ s,A s (j t)*T k (Function.update j t s)) := by
  simp_rw [hJ,mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · unfold lowerPull
    rw [←lowerWeight_slot_source J i (T k) C t]
    exact Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun s _=>by ring
  · calc
      _ = (∑ j,∑ s,omitWeight J i j t*J s (i t)*A (j t) s*T k j) :=
        Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun s _=>by ring
      _ = _ := by rw [lowerWeight_slot_exchange J i (T k) A t]; simp_rw [Finset.mul_sum]

omit [DecidableEq ι] in
/-- Algebraic cancellation of all Hessian-of-coordinate-map terms.
Both source and target covariant derivatives use their true
connection matrices. The derivative of each lower-slot weight is
the ordinary Leibniz product rule. -/
theorem covariant_contract_eq
    (J dJ C A : ι→ι→ℝ) (T U dT dU : ι→(κ→ι)→ℝ)
    (hJ : ∀ k b,dJ k b=(∑ s,J k s*C s b)-(∑ s,A k s*J s b))
    (hT : ∀ k i,vectorPush J T k i=lowerPull J U k i)
    (hD : ∀ k i,(∑ s,(dJ k s*T s i+J k s*dT s i))=
      (∑ j, lowerWeight J i j*dU k j)+
      ∑ t : κ,∑ j,omitWeight J i j t*dJ (j t) (i t)*U k j)
    (k : ι) (i : κ→ι) :
    (∑ s,J k s*covariantSlot C dT T s i)=
      ∑ j,lowerWeight J i j*covariantSlot A dU U k j := by
  rw [source_covariant_contract J dJ C A T dT hJ,hD]
  simp_rw [hT,derivative_weight_terms J dJ C A U hJ]
  rw [Finset.sum_sub_distrib,target_connection_upper J A U]
  unfold covariantSlot
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have he :
      (∑ t : κ,∑ j,lowerWeight J i j*(∑ s,A s (j t)*U k (Function.update j t s)))=
        ∑ j,lowerWeight J i j*(∑ t : κ,∑ s,A s (j t)*U k (Function.update j t s)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  ring

end CovariantSlots

section Naturality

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

end Naturality

lemma sum_fin_cons {ι : Type*} [Fintype ι] {n : ℕ} (f : (Fin (n+1)→ι)→ℝ) :
    (∑ j,f j)=∑ a : ι,∑ j : Fin n→ι,f (Fin.cons a j) := by
  rw [←Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1)=>ι)).symm _ _ fun j=>by simp

lemma lowerWeight_cons {ι : Type*} [Fintype ι] {n : ℕ} (J : ι→ι→ℝ)
    (i : Fin (n+1)→ι) (a : ι) (j : Fin n→ι) :
    lowerWeight J i (Fin.cons a j)=J a (i 0)*lowerWeight J (Fin.tail i) j := by
  unfold lowerWeight
  rw [Fin.prod_univ_succ]
  rfl


section InverseForm

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Mixed coordinate pullback, transforming the upper index by the
inverse matrix and each lower index by the forward matrix. -/
def mixedPull (J : Matrix ι ι ℝ) (T : ι → (κ → ι) → ℝ) (k : ι) (i : κ → ι) : ℝ :=
  vectorPush (fun a b => J⁻¹ a b) (lowerPull (fun a b => J a b) T) k i

lemma vectorPush_mixedPull (J : Matrix ι ι ℝ) (hJ : J.det ≠ 0)
    (T : ι → (κ → ι) → ℝ) (k : ι) (i : κ → ι) :
    vectorPush (fun a b => J a b) (mixedPull J T) k i =
      lowerPull (fun a b => J a b) T k i := by
  let v : ι → ℝ := fun s => lowerPull (fun a b => J a b) T s i
  change J.mulVec (J⁻¹.mulVec v) k = v k
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ),
    Matrix.one_mulVec]

/-- Solve the common intertwining identity for the source components.
The metric pullback and its nondegeneracy imply nonsingularity of the
actual Jacobian, so its inverse components are smooth on the domain. -/
theorem coordinateCovariant_mixedPull
    (e : ι → E) (π : ι → E →L[ℝ] ℝ) (hframe : ∀ u, u = ∑ i, π i u • e i)
    {U V : Set E} (hu : IsOpen U) (hv : IsOpen V)
    {F : E → E} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {G : E → Matrix ι ι ℝ} (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) V)
    (hs : ∀ y ∈ V, (G y).IsSymm) {g : E → Matrix ι ι ℝ}
    (hpb : ∀ z ∈ U, g z = (Coordinate.jacobian e π F z).transpose * G (F z) *
      Coordinate.jacobian e π F z)
    (hdg : ∀ z ∈ U, (g z).det ≠ 0) (hdG : ∀ y ∈ V, (G y).det ≠ 0)
    {T' : E → ι → (κ → ι) → ℝ}
    (hT' : ∀ k i, ContDiffOn ℝ ∞ (fun y => T' y k i) V)
    {x : E} (hx : x ∈ U) (a k : ι) (i : κ → ι) :
    let J := Coordinate.jacobian e π F
    coordinateCovariant e g (fun z => mixedPull (J z) (T' (F z))) x a k i =
      ∑ p, ∑ s, ∑ j, J x p a * (J x)⁻¹ k s *
        coordinateCovariant e G T' (F x) p s j *
        lowerWeight (fun b c => J x b c) i j := by
  intro J
  have hJdet (z : E) (hz : z ∈ U) : (J z).det ≠ 0 := by
    have hd := congrArg Matrix.det (hpb z hz)
    change (g z).det = ((J z).transpose * G (F z) * J z).det at hd
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    intro h0
    exact hdg z hz (by rw [hd, h0]; ring)
  have hJsm (b c : ι) : ContDiffOn ℝ ∞ (fun z => J z b c) U :=
    Coordinate.smooth_jacobian_entry e π hu hf b c
  let T := fun z => mixedPull (J z) (T' (F z))
  have hT (k₁ : ι) (i₁ : κ → ι) : ContDiffOn ℝ ∞ (fun z => T z k₁ i₁) U := by
    unfold T mixedPull vectorPush lowerPull lowerWeight
    refine ContDiffOn.sum fun s _ => (Coordinate.smooth_inv hJsm hJdet k₁ s).mul ?_
    exact ContDiffOn.sum fun j _ =>
      (contDiffOn_prod fun t _ => hJsm (j t) (i₁ t)).mul ((hT' s j).comp hf hm)
  have hEq : ∀ z ∈ U, ∀ k₁ i₁,
      vectorPush (fun b c => J z b c) (T z) k₁ i₁ =
      lowerPull (fun b c => J z b c) (T' (F z)) k₁ i₁ :=
    fun z hz k₁ i₁ => vectorPush_mixedPull (J z) (hJdet z hz) (T' (F z)) k₁ i₁
  let v : ι → ℝ := fun s => coordinateCovariant e g T x a s i
  let w : ι → ℝ := fun s =>
    ∑ j, lowerWeight (fun b c => J x b c) i j *
      (∑ p, J x p a * coordinateCovariant e G T' (F x) p s j)
  have hw : (J x).mulVec v = w := by
    funext s
    exact coordinateCovariant_pullback e π hframe hu hv hf hm hG hs hpb hdg hdG
      hT hT' hEq hx a s i
  have hvw := congrArg (fun r => (J x)⁻¹.mulVec r) hw
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hJdet x hx)),
    Matrix.one_mulVec] at hvw
  calc
    _ = ∑ s, (J x)⁻¹ k s * w s := congrFun hvw k
    _ = ∑ s, ∑ j, ∑ p, J x p a * (J x)⁻¹ k s *
        coordinateCovariant e G T' (F x) p s j *
        lowerWeight (fun b c => J x b c) i j := by
      unfold w
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ s, ∑ p, ∑ j, J x p a * (J x)⁻¹ k s *
        coordinateCovariant e G T' (F x) p s j *
        lowerWeight (fun b c => J x b c) i j :=
      Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end InverseForm

end TruthMines.Core.Geometry.Lorentzian.CoordinateTensor
