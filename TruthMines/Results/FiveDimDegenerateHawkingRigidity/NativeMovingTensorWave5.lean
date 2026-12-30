/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveAlgebra5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

def nativeTensorWave5 {n : ℕ} (g : Sym2Field5)
    (T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5) (k : Fin 5) (i : Fin n→Fin 5) : ℝ :=
  ∑ a : Fin 5,∑ b : Fin 5,(g x)⁻¹ a b*nativeTensorDerivative5 g (nativeTensorDerivative5 g T) x k
    (Fin.cons a (Fin.cons b i))

lemma nativeTensorDerivative_smooth5 {n : ℕ} {U : Set Vec5} (hu : IsOpen U)
    {g : Sym2Field5} {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U) (hd : ∀ z∈U,(g z).det≠0)
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U) (k : Fin 5) (i : Fin (n+1)→Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativeTensorDerivative5 g T z k i) U := by
  change ContDiffOn ℝ ∞ (fun z=>
    pderiv5 (i 0) (fun z=>T z k (Fin.tail i)) z+
    (∑ s,christoffel5 g z k (i 0) s*T z s (Fin.tail i))-
    ∑ a : Fin n,∑ s,christoffel5 g z s (i 0) (Fin.tail i a)*T z k (Function.update (Fin.tail i) a s)) U
  have hc (k a b : Fin 5) : ContDiffOn ℝ ∞ (fun z=>christoffel5 g z k a b) U :=
    Coordinate.smooth_christoffel basisVec5 hu hg hd k a b
  exact ((contDiffOn_pderiv5_of_isOpen hu (hT k (Fin.tail i)) (i 0)).add
    (ContDiffOn.sum fun s _=>(hc k (i 0) s).mul (hT s (Fin.tail i)))).sub
    (ContDiffOn.sum fun a _=>ContDiffOn.sum fun s _=>(hc s (i 0) (Fin.tail i a)).mul (hT k _))

lemma frameTensor_cons5 {n : ℕ} (B : Matrix (Fin 5) (Fin 5) ℝ)
    (T : Fin 5→(Fin (n+1)→Fin 5)→ℝ) (k a : Fin 5) (i : Fin n→Fin 5) :
    frameTensor B T k (Fin.cons a i)=
      ∑ s : Fin 5,B s a*frameTensor B (fun r j=>T r (Fin.cons s j)) k i := by
  unfold frameTensor mixedPull vectorPush lowerPull
  simp_rw [sum_fin_cons (f:=fun j : Fin (n+1)→Fin 5=>lowerWeight (fun a b=>B a b) (Fin.cons a i) j*T _ j),
    lowerWeight_cons,Fin.cons_zero,Fin.tail_cons,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _=>Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun j _=>by ring

lemma frameTensor_weighted_sum5 {n : ℕ} {ι : Type*} [Fintype ι]
    (B : Matrix (Fin 5) (Fin 5) ℝ) (w : ι→ℝ) (T : ι→Fin 5→(Fin n→Fin 5)→ℝ)
    (k : Fin 5) (i : Fin n→Fin 5) :
    frameTensor B (fun r j=>∑ a,w a*T a r j) k i=∑ a,w a*frameTensor B (T a) k i := by
  unfold frameTensor mixedPull vectorPush lowerPull
  simp only [Finset.mul_sum]
  calc
    _ = ∑ r : Fin 5,∑ a : ι,∑ j : Fin n→Fin 5,B⁻¹ k r*(lowerWeight (fun a b=>B a b) i j*(w a*T a r j)) := by
      exact Finset.sum_congr rfl fun r _=>Finset.sum_comm
    _ = ∑ a : ι,∑ r : Fin 5,∑ j : Fin n→Fin 5,B⁻¹ k r*(lowerWeight (fun a b=>B a b) i j*(w a*T a r j)) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun j _=>by ring

lemma frameTensor_trace_slot5 {n : ℕ} (M B : Matrix (Fin 5) (Fin 5) ℝ)
    (T : Fin 5→(Fin (n+2)→Fin 5)→ℝ) (k : Fin 5) (i : Fin n→Fin 5) :
    (∑ a : Fin 5,∑ b : Fin 5,M a b*frameTensor B T k (Fin.cons a (Fin.cons b i)))=
      frameTensor B (fun r j=>∑ s : Fin 5,∑ t : Fin 5,(B*M*B.transpose) s t*T r (Fin.cons s (Fin.cons t j))) k i := by
  let X : Matrix (Fin 5) (Fin 5) ℝ:=fun s t=>frameTensor B (fun r j=>T r (Fin.cons s (Fin.cons t j))) k i
  calc
    _ = ∑ a : Fin 5,∑ b : Fin 5,M a b*(∑ s : Fin 5,∑ t : Fin 5,B s a*B t b*X s t) := by
      simp only [frameTensor_cons5 (n:=n+1),frameTensor_cons5 (n:=n),Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun s _=>Finset.sum_congr rfl fun t _=>by unfold X; ring
    _ = ∑ s : Fin 5,∑ t : Fin 5,(B*M*B.transpose) s t*X s t := frame_contraction5 M B X
    _ = _ := by
      have he := frameTensor_weighted_sum5 B (fun _ : Fin 5=>1) (fun s r (j : Fin n→Fin 5)=>∑ t : Fin 5,(B*M*B.transpose) s t*T r (Fin.cons s (Fin.cons t j))) k i
      simp only [one_mul] at he
      rw [he]
      simp_rw [frameTensor_weighted_sum5]
      rfl

lemma movingFrameCovDerivative_congr_nhds5 {n : ℕ} (g B : Sym2Field5)
    {t u : Vec5→Fin 5→(Fin n→Fin 5)→ℝ} {x : Vec5}
    (h : ∀ k i,(fun z=>t z k i)=ᶠ[𝓝 x] fun z=>u z k i)
    (k : Fin 5) (i : Fin (n+1)→Fin 5) :
    movingFrameCovDerivative5 g B t x k i=movingFrameCovDerivative5 g B u x k i := by
  have hp : t x=u x := funext fun r=>funext fun j=>(h r j).eq_of_nhds
  have hd : (fun r j=>frameDirectional5 B (fun z=>t z r j) x (i 0))=
      fun r j=>frameDirectional5 B (fun z=>u z r j) x (i 0) := by
    funext r j
    unfold frameDirectional5
    exact Finset.sum_congr rfl fun a _=>by rw [pderiv5_congr_nhds (h r j) a]
  unfold movingFrameCovDerivative5
  rw [hp,hd]

/-- The twice-differentiated moving components contract to exactly
the native tensor wave. No tensorial field equation is inserted as
an assumption. -/
theorem nativeMovingTensorWave_eq5 {n : ℕ}
    {U : Set Vec5} (hu : IsOpen U) {g B : Sym2Field5}
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) U) (hdg : ∀ z∈U,(g z).det≠0)
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun z=>B z i j) U) (hdB : ∀ z∈U,(B z).det≠0)
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) U)
    {x : Vec5} (hx : x∈U) (k : Fin 5) (i : Fin n→Fin 5) :
    (∑ a : Fin 5,∑ b : Fin 5,(nativeFrameMetric5 g B x)⁻¹ a b*
      movingFrameCovDerivative5 g B (movingFrameCovDerivative5 g B (fun z=>frameTensor (B z) (T z))) x k
        (Fin.cons a (Fin.cons b i)))=frameTensor (B x) (nativeTensorWave5 g T x) k i := by
  have hEq (a b : Fin 5) :
      movingFrameCovDerivative5 g B (movingFrameCovDerivative5 g B (fun z=>frameTensor (B z) (T z))) x k
          (Fin.cons a (Fin.cons b i))=
        frameTensor (B x) (nativeTensorDerivative5 g (nativeTensorDerivative5 g T) x) k (Fin.cons a (Fin.cons b i)) := by
    let V:=fun z=>frameTensor (B z) (nativeTensorDerivative5 g T z)
    have he (p : Fin 5) (j : Fin (n+1)→Fin 5) :
        (fun z=>movingFrameCovDerivative5 g B (fun z=>frameTensor (B z) (T z)) z p j)=ᶠ[𝓝 x]
          fun z=>V z p j := by
      filter_upwards [hu.mem_nhds hx] with z hz
      exact movingFrameCovDerivative_eq5 hu g hB hdB hT hz p j
    calc
      _ = movingFrameCovDerivative5 g B V x k (Fin.cons a (Fin.cons b i)) :=
        movingFrameCovDerivative_congr_nhds5 g B he k _
      _ = _ := movingFrameCovDerivative_eq5 hu g hB hdB (nativeTensorDerivative_smooth5 hu hg hdg hT) hx k _
  simp_rw [hEq]
  rw [frameTensor_trace_slot5]
  unfold nativeFrameMetric5 nativeTensorWave5
  rw [nativeFrameInverse_congruence5 _ _ (hdg x hx) (hdB x hx)]

def frameSlotAction5 {n : ℕ} (C : Matrix (Fin 5) (Fin 5) ℝ)
    (t : Fin 5→(Fin n→Fin 5)→ℝ) (k : Fin 5) (i : Fin n→Fin 5) : ℝ :=
  (∑ s,C k s*t s i)-∑ l : Fin n,∑ s,C s (i l)*t k (Function.update i l s)

lemma movingFrameCovDerivative_cons5 {n : ℕ} (g B : Sym2Field5)
    (t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5) (a k : Fin 5) (i : Fin n→Fin 5) :
    movingFrameCovDerivative5 g B t x k (Fin.cons a i)=
      frameDirectional5 B (fun z=>t z k i) x a+frameSlotAction5 (movingFrameConnection5 g B x a) (t x) k i := by
  unfold movingFrameCovDerivative5 covariantSlot frameSlotAction5
  simp only [Fin.cons_zero,Fin.tail_cons]
  ring

lemma movingFrameCovDerivative_twoSlots5 {n : ℕ} (g B : Sym2Field5)
    (u : Vec5→Fin 5→(Fin (n+1)→Fin 5)→ℝ) (x : Vec5) (a b k : Fin 5) (i : Fin n→Fin 5) :
    movingFrameCovDerivative5 g B u x k (Fin.cons a (Fin.cons b i))=
      frameDirectional5 B (fun z=>u z k (Fin.cons b i)) x a+
      frameSlotAction5 (movingFrameConnection5 g B x a) (fun r j=>u x r (Fin.cons b j)) k i-
      ∑ s : Fin 5,movingFrameConnection5 g B x a s b*u x k (Fin.cons s i) := by
  rw [movingFrameCovDerivative_cons5]
  unfold frameSlotAction5
  let C : Fin 5→Fin 5→ℝ := fun j l=>movingFrameConnection5 g B x a j l
  let bi : Fin (n+1)→Fin 5 := Fin.cons b i
  let f : Fin (n+1)→ℝ := fun j=>∑ s : Fin 5,C s (bi j)*u x k (Function.update bi j s)
  change _+((∑ s,C k s*u x s (Fin.cons b i))-∑ j,f j)=_
  rw [Fin.sum_univ_succ f]
  simp only [f,bi,Fin.cons_zero,Fin.update_cons_zero,←Fin.cons_update,Fin.cons_succ]
  change _ = _ + ((∑ s,C k s*u x s (Fin.cons b i))-
    ∑ j : Fin n,∑ s,C s (i j)*u x k (Fin.cons b (Function.update i j s)))-
    ∑ s,C s b*u x k (Fin.cons s i)
  ring

lemma movingFrameSecondDerivative_cons5 {n : ℕ} (g B : Sym2Field5)
    (t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5) (a b k : Fin 5) (i : Fin n→Fin 5) :
    let D:=fun z r j c=>movingFrameCovDerivative5 g B t z r (Fin.cons c j)
    movingFrameCovDerivative5 g B (movingFrameCovDerivative5 g B t) x k (Fin.cons a (Fin.cons b i))=
      frameDirectional5 B (fun z=>D z k i b) x a+
      frameSlotAction5 (movingFrameConnection5 g B x a) (fun r j=>D x r j b) k i-
      ∑ s : Fin 5,movingFrameConnection5 g B x a s b*D x k i s :=
  movingFrameCovDerivative_twoSlots5 g B (movingFrameCovDerivative5 g B t) x a b k i

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
