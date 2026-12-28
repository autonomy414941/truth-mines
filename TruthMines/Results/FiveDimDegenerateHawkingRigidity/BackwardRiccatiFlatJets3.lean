/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiNodalPatch3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

/-- A convenient all-order zero extension criterion. The proof is a
genuine Fréchet smoothness bootstrap at every point of the degenerate
hypersurface; pointwise decay of the function alone would not suffice. -/
theorem smooth_flat_zero_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r₀ : ℝ} (hr₀ : 0<r₀) (f : Vec3 → F)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (modelPosSlab3 r₀))
    (hzero : ∀ z, z 0≤0 → f z=0)
    (hjets : ∀ k : ℕ, ∃ B : ℝ, 0≤B ∧ ∀ z∈modelPosSlab3 r₀,
      ‖iteratedFDeriv ℝ k f z‖≤B*(z 0)^2) :
    ContDiffOn ℝ (⊤ : ℕ∞) f (modelSlab3 r₀) := by
  classical
  let U := modelSlab3 r₀
  let V := modelPosSlab3 r₀
  have hU : IsOpen U := isOpen_modelSlab3 r₀
  have hV : IsOpen V := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
  let J (k : ℕ) (z : Vec3) : ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec3) F :=
    if 0<z 0 then iteratedFDeriv ℝ k f z else 0
  have hpos (k : ℕ) (z : Vec3) (hz : 0<z 0) :
      J k=ᶠ[𝓝 z] iteratedFDeriv ℝ k f := by
    have hc : Continuous (fun w : Vec3 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
    filter_upwards [hc.continuousAt.tendsto.eventually (lt_mem_nhds hz)] with w hw
    simp [J,hw]
  have hneg (k : ℕ) (z : Vec3) (hz : z 0<0) :
      J k=ᶠ[𝓝 z] fun _ => 0 := by
    have hc : Continuous (fun w : Vec3 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
    filter_upwards [hc.continuousAt.tendsto.eventually (gt_mem_nhds hz)] with w hw
    simp [J,not_lt_of_ge hw.le]
  have hzero_der (k : ℕ) (z : Vec3) (hz : z 0=0) :
      HasFDerivAt (J k) (0 : Vec3 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec3) F) z := by
    obtain ⟨B,hB,hB'⟩ := hjets k
    have hB0 : ∀ᶠ w in 𝓝 z, ‖J k w‖≤B*‖w-z‖^2 := by
      have hzU : z∈U := by change z 0<r₀; rw [hz]; exact hr₀
      filter_upwards [hU.mem_nhds hzU] with w hw
      have hcoord : |w 0|≤‖w-z‖ := by
        have h := PiLp.norm_apply_le (w-z) (0:Fin 3)
        simpa [Real.norm_eq_abs,hz] using h
      by_cases hp : 0<w 0
      · have hwV : w∈V := ⟨hp,hw⟩
        have heq : J k w=iteratedFDeriv ℝ k f w := by simp [J,hp]
        rw [heq]
        exact (hB' _ hwV).trans (mul_le_mul_of_nonneg_left
          (by rw [← sq_abs (w 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2) hB)
      · simp [J,hp]
        positivity
    have hBig : (J k) =O[𝓝 z] (fun w => ‖w-z‖^2) :=
      Asymptotics.IsBigO.of_bound B (hB0.mono fun w hw => by simpa [abs_of_nonneg (sq_nonneg ‖w-z‖)] using hw)
    have hLittle : (fun w : Vec3 => ‖w-z‖^2) =o[𝓝 z] (fun w => w-z) := by
      have htend : Tendsto (fun w : Vec3 => w-z) (𝓝 z) (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr tendsto_id
      exact (Asymptotics.isLittleO_norm_pow_id (E' := Vec3) (n := 2) (by omega)).comp_tendsto htend
    apply HasFDerivAt.of_isLittleO
    simpa [J,hz] using hBig.trans_isLittleO hLittle
  have hder (k : ℕ) (z : Vec3) (hz : z∈U) :
      HasFDerivAt (J k)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Vec3) F (J (k+1) z)) z := by
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Vec3) F).toContinuousLinearEquiv.toContinuousLinearMap
    change HasFDerivAt (J k) (L (J (k+1) z)) z
    rcases lt_trichotomy (z 0) 0 with hn|hn|hp
    · have hd : HasFDerivAt (J k) 0 z :=
        (hasFDerivAt_const (𝕜 := ℝ) (0:ContinuousMultilinearMap ℝ (fun _ : Fin k => Vec3) F) z).congr_of_eventuallyEq
          (hneg k z hn)
      rw [show J (k+1) z=0 by simp [J,not_lt_of_ge hn.le],L.map_zero]
      exact hd
    · rw [show J (k+1) z=0 by simp [J,hn],L.map_zero]
      exact hzero_der k z hn
    · have hzV : z∈V := ⟨hp,hz⟩
      have hs := hf.contDiffAt (hV.mem_nhds hzV)
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z :=
        (hs.iteratedFDeriv_right (i := k) (m := 1) (by simp)).differentiableAt (by simp)
      have hd' := hd.hasFDerivAt.congr_of_eventuallyEq (hpos k z hp)
      rw [fderiv_iteratedFDeriv] at hd'
      simpa [J,L,hp,Function.comp_def] using hd'
  have hEq (k : ℕ) : ∀ z∈U, iteratedFDeriv ℝ k f z=J k z := by
    induction k with
    | zero =>
      intro z hz
      by_cases hp : 0<z 0
      · simp [J,hp]
      · rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,hzero z (le_of_not_gt hp)]
        have hh : J 0 z=0 := by simp [J,hp]
        rw [hh]
        exact (continuousMultilinearCurryFin0 ℝ Vec3 F).symm.map_zero
    | succ k ih =>
      intro z hz
      have heq : iteratedFDeriv ℝ k f=ᶠ[𝓝 z] J k := by
        filter_upwards [hU.mem_nhds hz] with w hw
        exact ih w hw
      rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,heq.fderiv_eq,(hder k z hz).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Vec3) F).symm_apply_apply _
  apply contDiffOn_of_differentiableOn (n := ⊤)
  intro k hk z hz
  have heq : iteratedFDerivWithin ℝ k f U =ᶠ[𝓝 z] J k := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (iteratedFDerivWithin_of_isOpen k hU hw).trans (hEq k w hw)
  exact ((hder k z hz).differentiableAt.congr_of_eventuallyEq heq).differentiableWithinAt


/-- Uniform all-order bounds on a family of moving open domains. A
polynomial in the exponentially large frequencies has an exponential
bound in the slab index. The auxiliary weight distinguishes bounded
symbols from the superexponentially small switching errors. -/
def JetBoundUpTo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : ℕ → Set E) (f : ℕ → E → F) (w : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ B P : ℝ, 1≤B ∧ 1≤P ∧
    ∀ n z, z∈U n → ∀ j≤k, ‖iteratedFDeriv ℝ j (f n) z‖≤B*P^n*w n

def JetBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : ℕ → Set E) (f : ℕ → E → F) (w : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, JetBoundUpTo U f w k

namespace JetBound

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : ℕ → Set E} {f g : ℕ → E → F} {w : ℕ → ℝ}

theorem mono (hf : JetBound U f w) {V : ℕ → Set E}
    (hUV : ∀ n, V n⊆U n) : JetBound V f w := by
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf k
  exact ⟨B,P,hB,hP,fun n z hz j hj => h n z (hUV n hz) j hj⟩

theorem congr (hf : JetBound U f w) (hfg : ∀ n z, z∈U n → f n=ᶠ[𝓝 z] g n) :
    JetBound U g w := by
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf k
  exact ⟨B,P,hB,hP,fun n z hz j hj => by
    rw [← ((hfg n z hz).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact h n z hz j hj⟩

theorem add_up_to {k : ℕ} (hf : JetBoundUpTo U f w k) (hg : JetBoundUpTo U g w k)
    (hU : ∀ n, IsOpen (U n)) (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n)) (hw : ∀ n, 0≤w n) :
    JetBoundUpTo U (fun n z => f n z+g n z) w k := by
  obtain ⟨B,P,hB,hP,hfB⟩ := hf
  obtain ⟨C,Q,hC,hQ,hgB⟩ := hg
  refine ⟨B+C,max P Q,by linarith,(le_max_left _ _).trans' hP,?_⟩
  intro n z hz j hj
  change ‖iteratedFDeriv ℝ j (f n+g n) z‖≤_
  rw [iteratedFDeriv_add_apply ((hsf n).contDiffAt ((hU n).mem_nhds hz) |>.of_le (by simp))
    ((hsg n).contDiffAt ((hU n).mem_nhds hz) |>.of_le (by simp))]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (f n) z‖+‖iteratedFDeriv ℝ j (g n) z‖ := norm_add_le _ _
    _ ≤ B*P^n*w n+C*Q^n*w n := add_le_add (hfB n z hz j hj) (hgB n z hz j hj)
    _ ≤ B*(max P Q)^n*w n+C*(max P Q)^n*w n := by
      have hpowP := pow_le_pow_left₀ (show 0≤P by linarith) (le_max_left P Q) n
      have hpowQ := pow_le_pow_left₀ (show 0≤Q by linarith) (le_max_right P Q) n
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowP (by linarith)) (hw n))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowQ (by linarith)) (hw n))
    _ = _ := by ring

theorem add (hf : JetBound U f w) (hg : JetBound U g w)
    (hU : ∀ n, IsOpen (U n)) (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n)) (hw : ∀ n, 0≤w n) :
    JetBound U (fun n z => f n z+g n z) w :=
  fun k => add_up_to (hf k) (hg k) hU hsf hsg hw

theorem clm (hf : JetBound U f w) (L : F →L[ℝ] G)
    (hU : ∀ n, IsOpen (U n)) (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hw : ∀ n, 0≤w n) : JetBound U (fun n z => L (f n z)) w := by
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf k
  refine ⟨(1+‖L‖)*B,P,by nlinarith [norm_nonneg L],hP,?_⟩
  intro n z hz j hj
  have h1 := L.norm_iteratedFDeriv_comp_left (n := j) ((hsf n).contDiffAt ((hU n).mem_nhds hz) |>.of_le
    (show (j:ℕ∞ω)≤∞ by simp)) (le_refl _)
  change ‖iteratedFDeriv ℝ j (L ∘ f n) z‖≤_
  exact h1.trans ((mul_le_mul_of_nonneg_left (h n z hz j hj) (norm_nonneg L)).trans (by
    have hh := mul_nonneg (mul_nonneg (show 0≤B by linarith) (by positivity : 0≤P^n)) (hw n)
    nlinarith))

theorem fderiv (hf : JetBound U f w) : JetBound U (fun n z => fderiv ℝ (f n) z) w := by
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf (k+1)
  refine ⟨B,P,hB,hP,?_⟩
  intro n z hz j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact h n z hz (j+1) (by omega)

theorem mul_up_to {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → E → A}
    {w v : ℕ → ℝ} {k : ℕ} (hf : JetBoundUpTo U f w k) (hg : JetBoundUpTo U g v k)
    (hU : ∀ n, IsOpen (U n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n))
    (hw : ∀ n, 0≤w n) (hv : ∀ n, 0≤v n) :
    JetBoundUpTo U (fun n z => f n z*g n z) (fun n => w n*v n) k := by
  obtain ⟨B,P,hB,hP,hfB⟩ := hf
  obtain ⟨C,Q,hC,hQ,hgB⟩ := hg
  refine ⟨(2:ℝ)^k*B*C,P*Q,by
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB) hC,
    one_le_mul_of_one_le_of_one_le hP hQ,?_⟩
  intro n z hz j hj
  have hsf' := (hsf n).contDiffAt ((hU n).mem_nhds hz)
  have hsg' := (hsg n).contDiffAt ((hU n).mem_nhds hz)
  have hmul := norm_iteratedFDerivWithin_mul_le (hsf n) (hsg n) (hU n).uniqueDiffOn hz
    (n := j) (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn ((hsf'.mul hsg').of_le (by simp)) hz] at hmul
  calc
    _ ≤ _ := hmul
    _ ≤ ∑ i∈Finset.range (j+1), (j.choose i:ℝ)*(B*P^n*w n)*(C*Q^n*v n) := by
      apply Finset.sum_le_sum
      intro i hi
      have hii : i≤j := by simpa using Finset.mem_range.mp hi
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn (hsf'.of_le (by simp)) hz,
        iteratedFDerivWithin_eq_iteratedFDeriv (hU n).uniqueDiffOn (hsg'.of_le (by simp)) hz]
      have h1 := hfB n z hz i (hii.trans hj)
      have h2 := hgB n z hz (j-i) ((Nat.sub_le j i).trans hj)
      have hc : 0≤(j.choose i:ℝ) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _) (by positivity [hw n])
    _ = (2:ℝ)^j*(B*P^n*w n)*(C*Q^n*v n) := by
      rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum, Nat.sum_range_choose,Nat.cast_pow]
      norm_num
    _ ≤ _ := by
      have hp : (2:ℝ)^j≤(2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hj
      rw [mul_pow]
      calc
        _ ≤ (2:ℝ)^k*(B*P^n*w n)*(C*Q^n*v n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity [hw n])) (by positivity [hv n])
        _ = _ := by ring

theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ → E → A}
    {w v : ℕ → ℝ} (hf : JetBound U f w) (hg : JetBound U g v)
    (hU : ∀ n, IsOpen (U n))
    (hsf : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n))
    (hsg : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (g n) (U n))
    (hw : ∀ n, 0≤w n) (hv : ∀ n, 0≤v n) :
    JetBound U (fun n z => f n z*g n z) (fun n => w n*v n) :=
  fun k => mul_up_to (hf k) (hg k) hU hsf hsg hw hv

end JetBound

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
