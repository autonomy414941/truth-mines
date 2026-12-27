/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiAbsoluteJets3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

/-- All-order weighted symbols, on open bands of the actual native coordinates. -/
def WeightedSymbol {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : ℕ→Set E)
    (w : ℕ→ℝ) (f : ℕ→E→F) : Prop :=
  (∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n)) ∧ JetBound U f w

namespace WeightedSymbol
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U V : ℕ→Set E} {w v : ℕ→ℝ} {f g : ℕ→E→F}

theorem weight_mono (hf : WeightedSymbol U w f) (h : ∀ n, w n≤v n) :
    WeightedSymbol U v f := by
  refine ⟨hf.1,?_⟩
  intro k
  obtain ⟨B,P,hB,hP,hb⟩ := hf.2 k
  exact ⟨B,P,hB,hP,fun n z hz j hj => (hb n z hz j hj).trans
    (mul_le_mul_of_nonneg_left (h n) (by positivity))⟩

theorem restrict (hf : WeightedSymbol U w f) (h : ∀ n, V n⊆U n) :
    WeightedSymbol V w f := ⟨fun n => (hf.1 n).mono (h n),hf.2.mono h⟩

theorem shift (hf : WeightedSymbol U w f) (h : ∀ n, V n⊆U (n+1)) :
    WeightedSymbol V (fun n => w (n+1)) (fun n => f (n+1)) := by
  refine ⟨fun n => (hf.1 (n+1)).mono (h n),?_⟩
  intro k
  obtain ⟨B,P,hB,hP,hb⟩ := hf.2 k
  refine ⟨B*P,P,one_le_mul_of_one_le_of_one_le hB hP,hP,?_⟩
  intro n z hz j hj
  convert hb (n+1) z (h n hz) j hj using 1
  rw [pow_succ]
  ring

theorem congr (hf : WeightedSymbol U w f) (hU : ∀ n, IsOpen (U n))
    (heq : ∀ n z, z∈U n → f n z=g n z) : WeightedSymbol U w g := by
  refine ⟨fun n => (hf.1 n).congr (fun z hz => (heq n z hz).symm),?_⟩
  apply JetBound.congr hf.2
  intro n z hz
  filter_upwards [(hU n).mem_nhds hz] with x hx using heq n x hx

theorem zero (hw : ∀ n, 0≤w n) : WeightedSymbol U w (fun _ _ => (0:F)) := by
  refine ⟨fun _ => contDiffOn_const,JetBound.const_family _ 1 1 le_rfl le_rfl hw ?_⟩
  intro n
  simpa using hw n

theorem add (hU : ∀ n, IsOpen (U n)) (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol U w f) (hg : WeightedSymbol U w g) :
    WeightedSymbol U w (fun n z => f n z+g n z) :=
  ⟨fun n => (hf.1 n).add (hg.1 n),JetBound.add hf.2 hg.2 hU hf.1 hg.1 hw⟩

theorem neg (hf : WeightedSymbol U w f) : WeightedSymbol U w (fun n z => -f n z) :=
  ⟨fun n => (hf.1 n).neg,JetBound.neg hf.2⟩

theorem sub (hU : ∀ n, IsOpen (U n)) (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol U w f) (hg : WeightedSymbol U w g) :
    WeightedSymbol U w (fun n z => f n z-g n z) := by
  simpa only [sub_eq_add_neg] using add hU hw hf hg.neg

theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ→E→A}
    (hU : ∀ n, IsOpen (U n)) (hw : ∀ n, 0≤w n) (hv : ∀ n, 0≤v n)
    (hf : WeightedSymbol U w f) (hg : WeightedSymbol U v g) :
    WeightedSymbol U (fun n => w n*v n) (fun n z => f n z*g n z) :=
  ⟨fun n => (hf.1 n).mul (hg.1 n),JetBound.mul hf.2 hg.2 hU hf.1 hg.1 hw hv⟩

theorem smul_left {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ→E→A}
    (hU : ∀ n, IsOpen (U n)) (hw : ∀ n, 0≤w n)
    (hf : SmoothSymbol U f) (hg : WeightedSymbol U w g) :
    WeightedSymbol U w (fun n z => f n z*g n z) := by
  simpa only [one_mul] using mul hU (fun _ => zero_le_one) hw hf hg

theorem smul_right {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ→E→A}
    (hU : ∀ n, IsOpen (U n)) (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol U w f) (hg : SmoothSymbol U g) :
    WeightedSymbol U w (fun n z => f n z*g n z) := by
  simpa only [mul_one] using mul hU hw (fun _ => zero_le_one) hf hg

theorem clm (hU : ∀ n, IsOpen (U n)) (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol U w f) (L : F→L[ℝ]G) :
    WeightedSymbol U w (fun n z => L (f n z)) :=
  ⟨fun n => (hf.1 n).continuousLinearMap_comp L,JetBound.clm hf.2 L hU hf.1 hw⟩

theorem comp {V : ℕ→Set F} {g : ℕ→F→G}
    (hU : ∀ n, IsOpen (U n)) (hV : ∀ n, IsOpen (V n)) (hw : ∀ n, 0≤w n)
    (hg : WeightedSymbol V w g) (hf : SmoothSymbol U f)
    (hmaps : ∀ n, MapsTo (f n) (U n) (V n)) :
    WeightedSymbol U w (fun n z => g n (f n z)) :=
  ⟨fun n => (hg.1 n).comp (hf.1 n) (hmaps n),JetBound.comp hg.2 hf.2 hU hV hf.1 hg.1 hmaps hw⟩

theorem sum {ι : Type*} (s : Finset ι) (hU : ∀ n, IsOpen (U n)) (hw : ∀ n, 0≤w n)
    {f : ι→ℕ→E→F} (hf : ∀ i∈s, WeightedSymbol U w (f i)) :
    WeightedSymbol U w (fun n z => ∑ i∈s, f i n z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (U := U) (F := F) hw
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using add hU hw
      (hf i (Finset.mem_insert_self _ _)) (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem pderiv {U : ℕ→Set Vec3} {f : ℕ→Vec3→ℝ}
    (hU : ∀ n, IsOpen (U n)) (hw : ∀ n, 0≤w n) (hf : WeightedSymbol U w f) (i : Fin 3) :
    WeightedSymbol U w (fun n => pderiv3 i (f n)) := by
  have hs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ (f n) z) (U n) := fun n =>
    (hf.1 n).fderiv_of_isOpen (hU n) (by simp)
  have hj : WeightedSymbol U w (fun n z => fderiv ℝ (f n) z) := ⟨hs,hf.2.fderiv⟩
  exact clm hU hw hj (ContinuousLinearMap.apply ℝ ℝ (basisVec3 i))

end WeightedSymbol

/-- Projection onto an actual bounded physical coordinate, with its native norm. -/
theorem radialProjection_symbol {U : ℕ→Set Vec3} {R : ℝ}
    (hb : ∀ n z, z∈U n → |z 0|≤R) (hR : 1≤R) :
    SmoothSymbol U (fun _ z => z 0) := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)
  refine ⟨fun _ => p.contDiff.contDiffOn,?_⟩
  intro k
  refine ⟨R,1,hR,le_rfl,?_⟩
  intro n z hz j hj
  change ‖iteratedFDeriv ℝ j p z‖≤_
  simp only [one_pow,mul_one]
  rcases j with _ | _ | j
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    change |z 0|≤R
    exact hb n z hz
  · rw [norm_iteratedFDeriv_one, p.fderiv]
    exact (proj3_norm_le 0).trans hR
  · have he : fderiv ℝ (p : Vec3→ℝ) = fun _ => p := funext fun z => p.fderiv
    rw [← norm_iteratedFDeriv_fderiv,he,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    simp [show 0≤R by linarith]

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

def nativeTube (V : ℕ→Set ℝ) (n : ℕ) : Set Vec3 :=
  (fun z : Vec3 => -Real.log (z 0)) ⁻¹' V n ∩ {z | 0<z 0}

theorem nativeTube_open {V : ℕ→Set ℝ} (hV : ∀ n, IsOpen (V n)) (n : ℕ) :
    IsOpen (nativeTube V n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have h : ContinuousAt (fun z : Vec3 => -Real.log (z 0)) z :=
    ((Real.continuousAt_log hz.2.ne').comp (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous.continuousAt).neg
  exact inter_mem (h.preimage_mem_nhds ((hV n).mem_nhds hz.1))
    ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz.2))

theorem tube_radialBand (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, V n⊆C.timeBand n) (n : ℕ) {z : Vec3} (hz : z∈nativeTube V n) :
    z 0∈C.radialBand n := by
  have h := C.time_radialBand n (hV n hz.1)
  rwa [neg_neg,Real.exp_log hz.2] at h

theorem tube_radial_small (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, V n⊆C.timeBand n) (n : ℕ) {z : Vec3} (hz : z∈nativeTube V n) :
    z 0∈Ioo 0 C.capRadius := by
  have h := C.timeBand_radial n (hV n hz.1)
  rwa [neg_neg,Real.exp_log hz.2] at h

theorem tube_projection_symbol (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, V n⊆C.timeBand n) :
    SmoothSymbol (nativeTube V) (fun _ z => z 0) := by
  apply radialProjection_symbol (R := 1+C.capRadius)
  · intro n z hz
    rw [abs_of_pos hz.2]
    linarith [(C.tube_radial_small hV n hz).2]
  · linarith [C.capRadius_pos]

theorem tube_time_symbol (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n) :
    SmoothSymbol (nativeTube V) (fun _ z => -Real.log (z 0)) :=
  SmoothSymbol.comp (V := C.radialBand) (f := fun (_ : ℕ) (z : Vec3) => z 0)
    (g := fun (_ : ℕ) (r : ℝ) => -Real.log r)
    (nativeTube_open hV) (fun _ => isOpen_Ioo) C.logarithm_symbol
    (C.tube_projection_symbol hsub) (fun n _z hz => C.tube_radialBand hsub n hz)

theorem lift_time_symbol (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ→ℝ→F} {w : ℕ→ℝ}
    (hw : ∀ n, 0≤w n) (hf : WeightedSymbol V w f) :
    WeightedSymbol (nativeTube V) w (fun n z => f n (-Real.log (z 0))) :=
  WeightedSymbol.comp (nativeTube_open hV) hV hw hf (C.tube_time_symbol hV hsub) (fun _ _ hz => hz.1)

theorem lift_native_wave (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n)
    {f : ℕ→ℝ→ℂ} {w : ℕ→ℝ}
    (hw : ∀ n, 0≤w n) (hf : WeightedSymbol V w f) (m : ℕ→Fin 2→ℤ)
    {B P : ℝ} (hB : 1≤B) (hP : 1≤P) (hm : ∀ n i, |(m n i:ℝ)|≤B*P^n) :
    WeightedSymbol (nativeTube V) w (fun n => nativeWave (m n) (fun r => f n (-Real.log r))) := by
  have hU := nativeTube_open hV
  exact WeightedSymbol.clm hU hw
    (WeightedSymbol.smul_right hU hw (C.lift_time_symbol hV hsub hw hf) (phaseFactor_symbol m hB hP hm))
    Complex.reCLM

theorem tube_radial_coefficient (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n)
    (f : ℝ→ℝ) (hf : ∀ r∈Icc 0 C.capRadius, ContDiffAt ℝ (⊤ : ℕ∞) f r) :
    SmoothSymbol (nativeTube V) (fun _ z => f (z 0)) := by
  let I := fun _ : ℕ => Ioo 0 C.capRadius
  have hI : ∀ n, IsOpen (I n) := fun _ => isOpen_Ioo
  have hs := SmoothSymbol.fixed_on_compact hI isCompact_Icc (fun _ _ hx => ⟨hx.1.le,hx.2.le⟩) f hf
  exact SmoothSymbol.comp (nativeTube_open hV) hI hs (C.tube_projection_symbol hsub)
    (fun n z hz => C.tube_radial_small hsub n hz)

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
