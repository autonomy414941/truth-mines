/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiJetCalculus3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

/-- Smooth symbols with polynomial-in-frequency bounds, expressed as
exponential growth in the discrete slab index. -/
def SmoothSymbol {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : ℕ→Set E) (f : ℕ→E→F) : Prop :=
  (∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (f n) (U n)) ∧ JetBound U f (fun _ => 1)

namespace SmoothSymbol
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : ℕ→Set E} {f g : ℕ→E→F}

theorem const (p : ℕ→F) {B P : ℝ} (hB : 1≤B) (hP : 1≤P)
    (hb : ∀ n, ‖p n‖≤B*P^n) : SmoothSymbol U (fun n _ => p n) := by
  refine ⟨fun _ => contDiffOn_const,?_⟩
  exact JetBound.const_family p B P hB hP (fun _ => zero_le_one) (fun n => by simpa using hb n)

theorem fixed (c : F) : SmoothSymbol U (fun _ _ => c) :=
  const (fun _ => c) (B := 1+‖c‖) (P := 1) (by linarith [norm_nonneg c]) le_rfl
    (fun _ => by simp)

theorem add (hU : ∀ n, IsOpen (U n)) (hf : SmoothSymbol U f) (hg : SmoothSymbol U g) :
    SmoothSymbol U (fun n x => f n x+g n x) :=
  ⟨fun n => (hf.1 n).add (hg.1 n),JetBound.add hf.2 hg.2 hU hf.1 hg.1 (fun _ => zero_le_one)⟩

theorem neg (hf : SmoothSymbol U f) : SmoothSymbol U (fun n x => -f n x) :=
  ⟨fun n => (hf.1 n).neg,JetBound.neg hf.2⟩

theorem sub (hU : ∀ n, IsOpen (U n)) (hf : SmoothSymbol U f) (hg : SmoothSymbol U g) :
    SmoothSymbol U (fun n x => f n x-g n x) := by
  simpa only [sub_eq_add_neg] using add hU hf (neg hg)

theorem mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℕ→E→A}
    (hU : ∀ n, IsOpen (U n)) (hf : SmoothSymbol U f) (hg : SmoothSymbol U g) :
    SmoothSymbol U (fun n x => f n x*g n x) := by
  refine ⟨fun n => (hf.1 n).mul (hg.1 n),?_⟩
  simpa only [one_mul] using JetBound.mul hf.2 hg.2 hU hf.1 hg.1 (fun _ => zero_le_one) (fun _ => zero_le_one)

theorem clm (hU : ∀ n, IsOpen (U n)) (hf : SmoothSymbol U f) (L : F→L[ℝ]G) :
    SmoothSymbol U (fun n x => L (f n x)) :=
  ⟨fun n => (hf.1 n).continuousLinearMap_comp L,JetBound.clm hf.2 L hU hf.1 (fun _ => zero_le_one)⟩

theorem congr (hU : ∀ n, IsOpen (U n)) (hf : SmoothSymbol U f)
    (heq : ∀ n x, x∈U n → f n x=g n x) : SmoothSymbol U g := by
  refine ⟨fun n => (hf.1 n).congr (fun x hx => (heq n x hx).symm),?_⟩
  apply JetBound.congr hf.2
  intro n x hx
  filter_upwards [(hU n).mem_nhds hx] with y hy using heq n y hy

theorem comp {V : ℕ→Set F} {g : ℕ→F→G}
    (hU : ∀ n, IsOpen (U n)) (hV : ∀ n, IsOpen (V n))
    (hg : SmoothSymbol V g) (hf : SmoothSymbol U f) (hmaps : ∀ n, MapsTo (f n) (U n) (V n)) :
    SmoothSymbol U (fun n x => g n (f n x)) :=
  ⟨fun n => (hg.1 n).comp (hf.1 n) (hmaps n),
    JetBound.comp hg.2 hf.2 hU hV hf.1 hg.1 hmaps (fun _ => zero_le_one)⟩

theorem fixed_on_compact {K : Set E} (hU : ∀ n, IsOpen (U n)) (hK : IsCompact K)
    (hsub : ∀ n, U n⊆K) (f₀ : E→F) (hf : ∀ x∈K, ContDiffAt ℝ (⊤ : ℕ∞) f₀ x) :
    SmoothSymbol U (fun _ => f₀) :=
  ⟨fun n x hx => (hf x (hsub n hx)).contDiffWithinAt,JetBound.fixed_on_compact hK hU hsub f₀ hf⟩

end SmoothSymbol

/-- The exponential of a fixed linear function has bounded higher jets
whenever its value grows at most exponentially in the band index. -/
theorem exp_symbol {U : ℕ→Set ℝ} (c : ℝ) {B P : ℝ} (hB : 1≤B) (hP : 1≤P)
    (hb : ∀ n x, x∈U n → Real.exp (c*x)≤B*P^n) :
    SmoothSymbol U (fun _ x => Real.exp (c*x)) := by
  refine ⟨fun n => (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn,?_⟩
  intro k
  refine ⟨(1+|c|)^k*B,P,one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [abs_nonneg c])) hB,hP,?_⟩
  intro n x hx j hj
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_exp_const_mul,
    Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _),mul_one]
  have hp : |c|^j≤(1+|c|)^k :=
    (pow_le_pow_left₀ (abs_nonneg _) (by linarith) j).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg c]) hj)
  exact (mul_le_mul hp (hb n x hx) (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

namespace NativeModeChain

variable {M : DegenerateHorizonModelOpData}

def timeBand (C : NativeModeChain M) (n : ℕ) : Set ℝ :=
  Ioo (C.t n-C.L-C.h) (C.t n+C.h)

theorem isOpen_timeBand (C : NativeModeChain M) (n : ℕ) : IsOpen (C.timeBand n) := isOpen_Ioo

def capRadius (C : NativeModeChain M) : ℝ := Real.exp (-(C.t 0-C.L-C.h))

theorem capRadius_pos (C : NativeModeChain M) : 0<C.capRadius := Real.exp_pos _

theorem capRadius_small (C : NativeModeChain M) : C.capRadius<M.r₀ :=
  (C.domain 0 _ ⟨le_rfl,by linarith [C.L_pos,C.h_pos]⟩).1.2

theorem capRadius_native (C : NativeModeChain M) {r : ℝ} (hr : r∈Icc 0 C.capRadius) :
    r∈Ioo (-M.r₀) M.r₀ ∧ 0<M.a r := by
  have hR : r∈Ioo (-M.r₀) M.r₀ := ⟨by linarith [hr.1,M.hr₀],hr.2.trans_lt C.capRadius_small⟩
  refine ⟨hR,?_⟩
  by_cases hzero : r=0
  · rw [hzero]; exact M.a_pos
  have hrp : 0<r := lt_of_le_of_ne hr.1 (Ne.symm hzero)
  let t := -Real.log r
  have he : Real.exp (-t)=r := by dsimp [t]; rw [neg_neg,Real.exp_log hrp]
  have ht : C.t 0-C.L-C.h≤t := by
    have h := Real.log_le_log hrp hr.2
    rw [capRadius,Real.log_exp] at h
    linarith
  by_cases h1 : t≤C.t 0+C.h
  · have hh := (C.domain 0 t ⟨ht,h1⟩).2
    rwa [he] at hh
  · have h2 : C.t 0≤t := by linarith [C.h_pos,le_of_not_ge h1]
    obtain ⟨n,hn1,hn2⟩ := C.time_exists_cell h2
    have ht' : t∈Icc (C.t (n+1)-C.L-C.h) (C.t (n+1)+C.h) :=
      ⟨by linarith [C.time_succ n,hn1,C.h_pos],by linarith [hn2,C.h_pos]⟩
    have hh := (C.domain (n+1) t ht').2
    rwa [he] at hh

theorem timeBand_radial (C : NativeModeChain M) (n : ℕ) {t : ℝ} (ht : t∈C.timeBand n) :
    Real.exp (-t)∈Ioo 0 C.capRadius := by
  refine ⟨Real.exp_pos _,?_⟩
  unfold capRadius
  apply Real.exp_lt_exp.mpr
  have h := C.time_mono (Nat.zero_le n)
  exact by linarith [ht.1]

theorem time_exp_symbol (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun _ => Real.exp) := by
  have h := exp_symbol (U := C.timeBand) (1:ℝ)
    (B := 1+Real.exp (C.t 0+C.h)) (P := Real.exp C.L) (by linarith [Real.exp_pos (C.t 0+C.h)])
    (Real.one_le_exp_iff.mpr C.L_pos.le)
  have hb : ∀ n x, x∈C.timeBand n →
      Real.exp (1*x)≤(1+Real.exp (C.t 0+C.h))*Real.exp C.L^n := by
    intro n x hx
    rw [one_mul]
    have he : x≤C.t 0+C.h+(n:ℝ)*C.L := by linarith [hx.2,C.time_eq n]
    calc
      _ ≤ Real.exp (C.t 0+C.h+(n:ℝ)*C.L) := Real.exp_le_exp.mpr he
      _ = Real.exp (C.t 0+C.h)*(Real.exp C.L)^n := by rw [Real.exp_add,Real.exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simpa only [one_mul] using h hb

theorem radial_exp_symbol (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun _ t => Real.exp (-t)) := by
  have h := exp_symbol (U := C.timeBand) (-1:ℝ)
    (B := 1+C.capRadius) (P := 1) (by linarith [C.capRadius_pos]) le_rfl
  simpa only [neg_one_mul] using h (fun n x hx => by
    simp only [neg_one_mul,one_pow,mul_one]
    linarith [(C.timeBand_radial n hx).2])

theorem radial_coefficient_symbol (C : NativeModeChain M) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ→F)
    (hf : ∀ r∈Icc 0 C.capRadius, ContDiffAt ℝ (⊤ : ℕ∞) f r) :
    SmoothSymbol C.timeBand (fun _ t => f (Real.exp (-t))) := by
  let V := fun _ : ℕ => Ioo 0 C.capRadius
  have hV : ∀ n, IsOpen (V n) := fun _ => isOpen_Ioo
  have hs := SmoothSymbol.fixed_on_compact (U := V) hV isCompact_Icc
    (fun _ _ hx => ⟨hx.1.le,hx.2.le⟩) f hf
  exact SmoothSymbol.comp C.isOpen_timeBand hV hs C.radial_exp_symbol
    (fun n t ht => C.timeBand_radial n ht)

theorem inv_a_symbol (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun _ t => 1/M.a (Real.exp (-t))) := by
  apply C.radial_coefficient_symbol (fun r => 1/M.a r)
  intro r hr
  have h := C.capRadius_native hr
  exact contDiffAt_const.div (M.smooth_a.contDiffAt (isOpen_Ioo.mem_nhds h.1)) h.2.ne'

theorem drift_ratio_symbol (C : NativeModeChain M) (i : Fin 2) :
    SmoothSymbol C.timeBand (fun _ t => modelB M (Real.exp (-t)) i/M.a (Real.exp (-t))) := by
  apply C.radial_coefficient_symbol (fun r => modelB M r i/M.a r)
  intro r hr
  have h := C.capRadius_native hr
  have hn := isOpen_Ioo.mem_nhds h.1
  have hB : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => modelB M r i) r := by
    fin_cases i
    · exact M.smooth_b₁.contDiffAt hn
    · exact M.smooth_b₂.contDiffAt hn
  exact hB.div (M.smooth_a.contDiffAt hn) h.2.ne'

theorem gamma_ratio_symbol (C : NativeModeChain M) (i j : Fin 2) :
    SmoothSymbol C.timeBand (fun _ t => M.γInv (Real.exp (-t)) i j/M.a (Real.exp (-t))) := by
  apply C.radial_coefficient_symbol (fun r => M.γInv r i j/M.a r)
  intro r hr
  have h := C.capRadius_native hr
  have hn := isOpen_Ioo.mem_nhds h.1
  exact ((M.smooth_γInv i j).contDiffAt hn).div (M.smooth_a.contDiffAt hn) h.2.ne'

theorem frequency_symbol (C : NativeModeChain M) (i : Fin 2) :
    SmoothSymbol C.timeBand (fun n _ => (C.m n i:ℝ)) := by
  obtain ⟨B,P,hB,hP,hbound⟩ := C.frequencyBound
  exact SmoothSymbol.const _ hB hP (fun n => by simpa [Real.norm_eq_abs] using hbound n i)

theorem radialDrift_symbol (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun _ => nativeRadialDrift M) := by
  apply C.radial_coefficient_symbol (fun r => 1-M.c₀ r/M.a r)
  intro r hr
  have h := C.capRadius_native hr
  have hn := isOpen_Ioo.mem_nhds h.1
  exact contDiffAt_const.sub ((M.smooth_c₀.contDiffAt hn).div (M.smooth_a.contDiffAt hn) h.2.ne')

theorem cylDrift_symbol (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun n => M.cylDrift (C.m n 0) (C.m n 1)) := by
  have hU := C.isOpen_timeBand
  have hfreq := C.frequency_symbol
  have hΩ₁ := SmoothSymbol.mul hU ((SmoothSymbol.fixed (U := C.timeBand) M.Ω₁)) (hfreq 0)
  have hΩ₂ := SmoothSymbol.mul hU ((SmoothSymbol.fixed (U := C.timeBand) M.Ω₂)) (hfreq 1)
  have hω := SmoothSymbol.add hU hΩ₁ hΩ₂
  have hE := SmoothSymbol.mul hU (SmoothSymbol.mul hU C.time_exp_symbol C.inv_a_symbol) hω
  have hb₁ := SmoothSymbol.mul hU (C.drift_ratio_symbol 0) (hfreq 0)
  have hb₂ := SmoothSymbol.mul hU (C.drift_ratio_symbol 1) (hfreq 1)
  apply SmoothSymbol.congr hU ((SmoothSymbol.add hU (SmoothSymbol.add hU hE hb₁) hb₂))
  intro n t ht
  simp [DegenerateHorizonModelOpData.cylDrift,modelB]
  ring

theorem cylQuad_symbol (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun n => M.cylQuad (C.m n 0) (C.m n 1)) := by
  have hU := C.isOpen_timeBand
  have hterm (i j : Fin 2) := SmoothSymbol.mul hU
    (SmoothSymbol.mul hU (C.gamma_ratio_symbol i j) (C.frequency_symbol i)) (C.frequency_symbol j)
  have hsum := SmoothSymbol.add hU
    (SmoothSymbol.add hU (hterm 0 0) (hterm 0 1)) (SmoothSymbol.add hU (hterm 1 0) (hterm 1 1))
  apply SmoothSymbol.congr hU hsum
  intro n t ht
  simp [DegenerateHorizonModelOpData.cylQuad,Fin.sum_univ_two]
  ring

theorem cyl_ODE_coefficient_symbols (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun n t => (nativeRadialDrift M t:ℂ)-
      2*Complex.I*(M.cylDrift (C.m n 0) (C.m n 1) t:ℂ)) ∧
    SmoothSymbol C.timeBand (fun n t => (M.cylQuad (C.m n 0) (C.m n 1) t:ℂ)) := by
  have hU := C.isOpen_timeBand
  have h1 := SmoothSymbol.clm hU C.radialDrift_symbol Complex.ofRealCLM
  have h2 := SmoothSymbol.clm hU C.cylDrift_symbol Complex.ofRealCLM
  have h3 := SmoothSymbol.mul hU (SmoothSymbol.fixed (U := C.timeBand) (2*Complex.I)) h2
  exact ⟨SmoothSymbol.sub hU h1 h3,SmoothSymbol.clm hU C.cylQuad_symbol Complex.ofRealCLM⟩

end NativeModeChain

namespace SmoothSymbol

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : ℕ→Set E} {f : ℕ→E→F}

theorem restrict (hf : SmoothSymbol U f) (hUV : ∀ n, V n⊆U n) :
    SmoothSymbol V f :=
  ⟨fun n => (hf.1 n).mono (hUV n),hf.2.mono hUV⟩

theorem shift (hf : SmoothSymbol U f) (hUV : ∀ n, V n⊆U (n+1)) :
    SmoothSymbol V (fun n => f (n+1)) := by
  refine ⟨fun n => (hf.1 (n+1)).mono (hUV n),?_⟩
  intro k
  obtain ⟨B,P,hB,hP,h⟩ := hf.2 k
  refine ⟨B*P,P,one_le_mul_of_one_le_of_one_le hB hP,hP,?_⟩
  intro n z hz j hj
  exact (h (n+1) z (hUV n hz) j hj).trans_eq (by rw [pow_succ]; ring)

end SmoothSymbol

namespace NativeModeChain

variable {M : DegenerateHorizonModelOpData}

theorem logDerivative_symbol (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun n => (C.aligned n).g) := by
  have hU := C.isOpen_timeBand
  have hs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (C.aligned n).g (C.timeBand n) :=
    fun n => (C.aligned n).smooth_g
  have hD := C.cylDrift_symbol
  have hQ := C.cylQuad_symbol
  obtain ⟨BD,PD,hBD,hPD,hDB⟩ := hD.2 0
  obtain ⟨BQ,PQ,hBQ,hPQ,hQB⟩ := hQ.2 0
  let P := max C.ρ (max PD PQ)
  let B := 2+(C.κ/2)*C.S 0+BD+BQ
  have hP : 1≤P := C.ρ_gt.le.trans (le_max_left _ _)
  have hB : 1≤B := by dsimp [B]; nlinarith [mul_pos C.κ_pos (C.scale_pos 0)]
  have hBase : JetBoundUpTo C.timeBand (fun n => (C.aligned n).g) (fun _ => 1) 0 := by
    refine ⟨B,P,hB,hP,?_⟩
    intro n t ht j hj
    have hj0 : j=0 := by omega
    subst j
    simp only [norm_iteratedFDeriv_zero,mul_one]
    let D := M.cylDrift (C.m n 0) (C.m n 1) t
    let Q := M.cylQuad (C.m n 0) (C.m n 1) t
    let K := nativeGap M (C.m n) t
    let p := Complex.I*(D:ℂ)-(K:ℂ)
    have hg := (C.aligned n).root_error t ⟨ht.1.le,ht.2.le⟩
    have hDB' := hDB n t ht 0 le_rfl
    have hQB' := hQB n t ht 0 le_rfl
    simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,mul_one] at hDB' hQB'
    change |D|≤BD*PD^n at hDB'
    change |Q|≤BQ*PQ^n at hQB'
    have hKup : K≤1+|Q| := by
      have h : Q-D^2≤(1+|Q|)^2 := by
        nlinarith [le_abs_self Q,abs_nonneg Q,sq_nonneg D]
      exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))
    have hK : 0≤K := Real.sqrt_nonneg _
    have hp : ‖p‖≤|D|+K := by
      have h := norm_sub_le (Complex.I*(D:ℂ)) (K:ℂ)
      simpa [p,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hK] using h
    have hP1 : C.ρ^n≤P^n := pow_le_pow_left₀ (by linarith [C.ρ_gt]) (le_max_left _ _) n
    have hP2 : PD^n≤P^n := pow_le_pow_left₀ (by linarith) ((le_max_left PD PQ).trans (le_max_right _ _)) n
    have hP3 : PQ^n≤P^n := pow_le_pow_left₀ (by linarith) ((le_max_right PD PQ).trans (le_max_right _ _)) n
    have hA := (C.correction n).2
    rw [C.scale_eq n] at hA
    calc
      ‖(C.aligned n).g t‖ = ‖((C.aligned n).g t-p)+p‖ := by ring_nf
      _ ≤ ‖(C.aligned n).g t-p‖+‖p‖ := norm_add_le _ _
      _ ≤ C.A n+(|D|+K) := add_le_add hg hp
      _ ≤ (C.κ/2*C.S 0)*C.ρ^n+BD*PD^n+(1+BQ*PQ^n) := by linarith [hA,hDB',hQB',hKup]
      _ ≤ (C.κ/2*C.S 0)*P^n+BD*P^n+(P^n+BQ*P^n) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hP1
          (mul_nonneg (div_nonneg C.κ_pos.le (by norm_num)) (C.scale_pos 0).le))
          (mul_le_mul_of_nonneg_left hP2 (by linarith))) (add_le_add (one_le_pow₀ hP)
            (mul_le_mul_of_nonneg_left hP3 (by linarith)))
      _ ≤ B*P^n := by dsimp [B]; nlinarith [show 0≤P^n by positivity]
  obtain ⟨hc,hq⟩ := C.cyl_ODE_coefficient_symbols
  refine ⟨hs,JetBound.quadratic_ode hU hs hc.1 hq.1 ?_ hBase hc.2 hq.2⟩
  intro n t ht
  simpa [pow_two] using ((C.aligned n).g_ode t ht).deriv

theorem unitPhase_symbol (C : NativeModeChain M) :
    SmoothSymbol C.timeBand (fun n => (C.aligned n).unitPhase) := by
  have hs : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (C.aligned n).unitPhase (C.timeBand n) :=
    fun n => (C.aligned n).unitPhase_smooth
  have hU := C.isOpen_timeBand
  have hg := SmoothSymbol.clm hU C.logDerivative_symbol Complex.imCLM
  have hgc := SmoothSymbol.clm hU hg Complex.ofRealCLM
  have hI := SmoothSymbol.mul hU (SmoothSymbol.fixed (U := C.timeBand) Complex.I) hgc
  have h0 : JetBoundUpTo C.timeBand (fun n => (C.aligned n).unitPhase) (fun _ => 1) 0 := by
    refine ⟨1,1,le_rfl,le_rfl,?_⟩
    intro n t ht j hj
    have h : j=0 := by omega
    subst j
    simp only [norm_iteratedFDeriv_zero,(C.aligned n).unitPhase_norm,one_pow,mul_one,le_rfl]
  exact ⟨hs,JetBound.linear_ode hU hs hI.1 (fun n t ht => ((C.aligned n).unitPhase_deriv t).deriv) h0 hI.2 (fun _ => zero_le_one)⟩

def leftBand (C : NativeModeChain M) (n : ℕ) : Set ℝ :=
  Ioo (C.t n-C.h) (C.t n-C.h/4)

def rightBand (C : NativeModeChain M) (n : ℕ) : Set ℝ :=
  Ioo (C.t n+C.h/4) (C.t n+C.h)

def switchWeight (C : NativeModeChain M) (n : ℕ) : ℝ :=
  Real.exp (-(C.κ*C.h/8)*C.S n)

theorem switchWeight_pos (C : NativeModeChain M) (n : ℕ) : 0<C.switchWeight n :=
  Real.exp_pos _

theorem leftBand_subset (C : NativeModeChain M) (n : ℕ) :
    C.leftBand n⊆C.timeBand n ∧ C.leftBand n⊆C.timeBand (n+1) := by
  constructor <;> intro t ht
  · exact ⟨by linarith [ht.1,C.L_pos],by linarith [ht.2,C.h_pos]⟩
  · exact ⟨by linarith [ht.1,C.time_succ n],by linarith [ht.2,C.time_succ n,C.L_pos,C.h_pos]⟩

theorem rightBand_subset (C : NativeModeChain M) (n : ℕ) :
    C.rightBand n⊆C.timeBand n ∧ C.rightBand n⊆C.timeBand (n+1) := by
  constructor <;> intro t ht
  · exact ⟨by linarith [ht.1,C.L_pos,C.h_pos],ht.2⟩
  · exact ⟨by linarith [ht.1,C.time_succ n,C.h_pos],by linarith [ht.2,C.time_succ n,C.L_pos]⟩

def leftRelative (C : NativeModeChain M) (n : ℕ) (t : ℝ) : ℂ :=
  (C.aligned (n+1)).f t/(‖(C.aligned n).f t‖:ℂ)

def rightRelative (C : NativeModeChain M) (n : ℕ) (t : ℝ) : ℂ :=
  (C.aligned n).f t/(‖(C.aligned (n+1)).f t‖:ℂ)

theorem relative_smooth {m m' : Fin 2→ℤ} {a b c d A B : ℝ}
    (F : NativeExactMode M m a b A) (G : NativeExactMode M m' c d B)
    {U : Set ℝ} (_hU : IsOpen U) (h1 : U⊆Ioo a b) (h2 : U⊆Ioo c d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => F.f t/(‖G.f t‖:ℂ)) U := by
  intro t ht
  have hf := F.smooth_f.contDiffAt (isOpen_Ioo.mem_nhds (h1 ht))
  have hg := G.smooth_f.contDiffAt (isOpen_Ioo.mem_nhds (h2 ht))
  have hn := ContDiffAt.norm ℂ hg (G.nonzero_f t)
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (‖G.f t‖:ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t hn
  simpa only [div_eq_mul_inv] using
    (hf.mul (hi.fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (G.nonzero_f t))))).contDiffWithinAt

theorem leftRelative_smooth (C : NativeModeChain M) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (C.leftRelative n) (C.leftBand n) :=
  relative_smooth _ _ isOpen_Ioo (C.leftBand_subset n).2 (C.leftBand_subset n).1

theorem rightRelative_smooth (C : NativeModeChain M) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (C.rightRelative n) (C.rightBand n) :=
  relative_smooth _ _ isOpen_Ioo (C.rightBand_subset n).1 (C.rightBand_subset n).2

theorem leftRelative_small (C : NativeModeChain M) (n : ℕ) {t : ℝ} (ht : t∈C.leftBand n) :
    ‖C.leftRelative n t‖≤C.switchWeight n := by
  have hgap : C.t n-t≥C.h/4 := by linarith [ht.2]
  have hdom := (C.aligned_dominance n).1 t ⟨ht.1.le,by linarith [ht.2,C.h_pos]⟩
  unfold leftRelative switchWeight
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hnorm : 0<‖(C.aligned n).f t‖ := norm_pos_iff.mpr ((C.aligned n).nonzero_f t)
  apply (div_le_iff₀ hnorm).mpr
  rw [mul_comm]
  refine hdom.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnorm.le)
  nlinarith [mul_nonneg (mul_nonneg C.κ_pos.le (C.scale_pos n).le) (show 0≤C.t n-t-C.h/4 by linarith)]

theorem rightRelative_small (C : NativeModeChain M) (n : ℕ) {t : ℝ} (ht : t∈C.rightBand n) :
    ‖C.rightRelative n t‖≤C.switchWeight n := by
  have hgap : t-C.t n≥C.h/4 := by linarith [ht.1]
  have hdom := (C.aligned_dominance n).2 t ⟨by linarith [ht.1,C.h_pos],ht.2.le⟩
  unfold rightRelative switchWeight
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hnorm : 0<‖(C.aligned (n+1)).f t‖ := norm_pos_iff.mpr ((C.aligned (n+1)).nonzero_f t)
  apply (div_le_iff₀ hnorm).mpr
  rw [mul_comm]
  refine hdom.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hnorm.le)
  nlinarith [mul_nonneg (mul_nonneg C.κ_pos.le (C.scale_pos n).le) (show 0≤t-C.t n-C.h/4 by linarith)]

/-- Small normalized minor mode to every derivative order: no reciprocal
absolute dominant amplitude occurs in the ODE for this ratio. -/
theorem leftRelative_jets (C : NativeModeChain M) :
    JetBound C.leftBand C.leftRelative C.switchWeight := by
  have hU : ∀ n, IsOpen (C.leftBand n) := fun _ => isOpen_Ioo
  have hg := C.logDerivative_symbol
  have g₀ := hg.restrict (fun n => (C.leftBand_subset n).1)
  have g₁ := hg.shift (fun n => (C.leftBand_subset n).2)
  have g₀r := SmoothSymbol.clm hU g₀ Complex.reCLM
  have g₀c := SmoothSymbol.clm hU g₀r Complex.ofRealCLM
  have hcoef := SmoothSymbol.sub hU g₁ g₀c
  apply JetBound.linear_ode hU C.leftRelative_smooth hcoef.1
    (fun n t ht => (NativeExactMode.relative_deriv (C.aligned (n+1)) (C.aligned n) t).deriv) _ hcoef.2
    (fun n => (C.switchWeight_pos n).le)
  refine ⟨1,1,le_rfl,le_rfl,?_⟩
  intro n t ht j hj
  have hi : j=0 := by omega
  subst j
  simpa only [norm_iteratedFDeriv_zero,one_pow,one_mul] using C.leftRelative_small n ht

theorem rightRelative_jets (C : NativeModeChain M) :
    JetBound C.rightBand C.rightRelative C.switchWeight := by
  have hU : ∀ n, IsOpen (C.rightBand n) := fun _ => isOpen_Ioo
  have hg := C.logDerivative_symbol
  have g₀ := hg.restrict (fun n => (C.rightBand_subset n).1)
  have g₁ := hg.shift (fun n => (C.rightBand_subset n).2)
  have g₁r := SmoothSymbol.clm hU g₁ Complex.reCLM
  have g₁c := SmoothSymbol.clm hU g₁r Complex.ofRealCLM
  have hcoef := SmoothSymbol.sub hU g₀ g₁c
  apply JetBound.linear_ode hU C.rightRelative_smooth hcoef.1
    (fun n t ht => (NativeExactMode.relative_deriv (C.aligned n) (C.aligned (n+1)) t).deriv) _ hcoef.2
    (fun n => (C.switchWeight_pos n).le)
  refine ⟨1,1,le_rfl,le_rfl,?_⟩
  intro n t ht j hj
  have hi : j=0 := by omega
  subst j
  simpa only [norm_iteratedFDeriv_zero,one_pow,one_mul] using C.rightRelative_small n ht

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
