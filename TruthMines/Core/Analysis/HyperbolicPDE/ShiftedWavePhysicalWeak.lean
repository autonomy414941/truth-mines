module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWavePhaseTransport
public import TruthMines.Core.Analysis.HyperbolicPDE.EuclideanShiftedWave
public import Mathlib.Analysis.InnerProductSpace.Dual
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyUniqueness

/-!
# The original moving spatial tests and physical momentum

Terminal spatial test fields give one vector-valued Bochner primitive in the
energy dual. Conversely that primitive recovers *every* moving test by an
absolutely-continuous Green identity, including the incoming physical momentum.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter InnerProductSpace
open scoped Interval Topology
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The equivalence uses one common null set, even when the Hilbert space is
not separable. Neither a time trace nor an energy inequality enters the tests. -/
theorem terminal_tests_iff_primitive {s t : ℝ} (st : s ≤ t) {p d : ℝ → V} {p₀ : V}
    (ip : Integrable p (slab s t)) (id : Integrable d (slab s t)) :
    (∀ φ : ℝ → V, ContDiff ℝ 1 φ → φ t = 0 →
      -(∫ r, inner ℝ (p r) (deriv φ r) ∂slab s t) =
        (∫ r, inner ℝ (d r) (φ r) ∂slab s t) + inner ℝ p₀ (φ s)) ↔
      p =ᵐ[slab s t] fun r => p₀ + ∫ y in s..r, d y := by
  constructor
  · intro h
    apply first_order_weak_primitive st ip id
    intro η z dη ht
    let φ := fun r => η r • z
    have cφ : ContDiff ℝ 1 φ := dη.smul contDiff_const
    have dφ (r : ℝ) : deriv φ r = deriv η r • z :=
      ((((contDiff_one_iff_deriv.mp dη).1 r).hasDerivAt).smul_const z).deriv
    have e := h φ cφ (by simp [φ,ht])
    have iq := integrable_inner_slab_test id cφ.continuous
    simpa only [dφ,φ,real_inner_smul_right] using And.intro iq e
  · intro h φ cφ ht
    let P := fun r => p₀ + ∫ z in s..r, d z
    let W := fun r => ∫ z in t..r, deriv φ z
    have cD := (contDiff_one_iff_deriv.mp cφ).2
    have w (r : ℝ) : W r=φ r := by
      have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y (_ : y ∈ uIcc t r) => ((contDiff_one_iff_deriv.mp cφ).1 y).hasDerivAt)
        (cD.intervalIntegrable t r)
      simpa only [W,ht,sub_zero] using hh
    have G := ac_dual_green (c:=s) (d:=t) left_mem_uIcc right_mem_uIcc p₀
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le st).2 id) (cD.intervalIntegrable s t)
    change (∫ r in s..t, inner ℝ (P r) (deriv φ r) + inner ℝ (d r) (W r)) =
      inner ℝ (P t) (W t) - inner ℝ (P s) (W s) at G
    have fs : P s = p₀ := by simp [P]
    simp_rw [w] at G
    rw [ht,inner_zero_right,zero_sub,fs,intervalIntegral.integral_of_le st] at G
    have hE : (fun r => inner ℝ (P r) (deriv φ r) + inner ℝ (d r) (φ r)) =ᵐ[slab s t]
        fun r => inner ℝ (p r) (deriv φ r) + inner ℝ (d r) (φ r) := by
      filter_upwards [h] with r hr
      change p r=P r at hr
      rw [hr]
    rw [integral_congr_ae hE,
      integral_add (integrable_inner_slab_test ip cD) (integrable_inner_slab_test id cφ.continuous)] at G
    linarith only [G]


/-- Apply the weak/primitive equivalence to an uncombined flux and load. In
particular the three separate integrability requirements of the physical weak
formulation are consequences, not additional hypotheses on a solution. -/
theorem terminal_flux_pairing_iff {s t : ℝ} (st : s≤t) (p a l : ℝ → V) (p₀ : V)
    (ip : Integrable p (slab s t)) (ia : Integrable a (slab s t)) (il : Integrable l (slab s t))
    (P A L : ℝ → V → ℝ) (P₀ : V → ℝ)
    (pp : ∀ r v, inner ℝ (p r) v=P r v) (ap : ∀ r v, inner ℝ (a r) v=A r v)
    (lp : ∀ r v, inner ℝ (l r) v=L r v) (pi : ∀ v, inner ℝ p₀ v=P₀ v) :
    (∀ φ : ℝ → V, ContDiff ℝ 1 φ → φ t=0 →
      Integrable (fun r => P r (deriv φ r)) (slab s t) ∧
      Integrable (fun r => A r (φ r)) (slab s t) ∧
      Integrable (fun r => L r (φ r)) (slab s t) ∧
      -(∫ r, P r (deriv φ r) ∂slab s t) + (∫ r, A r (φ r) ∂slab s t) =
        (∫ r, L r (φ r) ∂slab s t) + P₀ (φ s)) ↔
      p =ᵐ[slab s t] fun r => p₀+∫ y in s..r,l y-a y := by
  have q := terminal_tests_iff_primitive (p₀:=p₀) st ip (il.sub ia)
  constructor
  · intro h; apply q.mp
    intro φ cf ht
    obtain ⟨_,_,_,eq⟩ := h φ cf ht
    have ilφ := integrable_inner_slab_test il cf.continuous
    have iaφ := integrable_inner_slab_test ia cf.continuous
    change -(∫ r,inner ℝ (p r) (deriv φ r) ∂slab s t)=
      (∫ r,inner ℝ (l r-a r) (φ r) ∂slab s t)+inner ℝ p₀ (φ s)
    simp_rw [inner_sub_left]
    rw [integral_sub ilφ iaφ]
    simp only [pp,lp,ap,pi]
    linarith only [eq]
  · intro h φ cf ht
    have eq := q.mpr h φ cf ht
    have im := integrable_inner_slab_test ip (contDiff_one_iff_deriv.mp cf).2
    have iaφ := integrable_inner_slab_test ia cf.continuous
    have ilφ := integrable_inner_slab_test il cf.continuous
    change -(∫ r,inner ℝ (p r) (deriv φ r) ∂slab s t)=
      (∫ r,inner ℝ (l r-a r) (φ r) ∂slab s t)+inner ℝ p₀ (φ s) at eq
    simp_rw [inner_sub_left] at eq
    rw [integral_sub ilφ iaφ] at eq
    simp only [pp,lp,ap,pi] at eq
    exact ⟨by simpa only [pp] using im,by simpa only [ap] using iaφ,
      by simpa only [lp] using ilφ,by linarith only [eq]⟩

/-- Terminal moving spatial tests for the two physical Hilbert spaces. This is
only a coordinate-free spelling of momentum and divergence, not material coordinates. -/
def PhysicalTests (J : V →L[ℝ] H) (K : ℝ → V →L[ℝ] V) (M : ℝ → H →L[ℝ] H)
    (C : ℝ → V →L[ℝ] H) {s t : ℝ} (x₀ : Phase V H) (f : TimeL2 H s t)
    (u : TimeL2 V s t) (w : TimeL2 H s t) : Prop :=
  (∀ᵐ r ∂slab s t, J (u r)=J x₀.ofLp.1+∫ y in s..r,w y) ∧
  ∀ φ : ℝ → V, ContDiff ℝ 1 φ → φ t=0 →
    let p := fun r => inner ℝ (M r (w r)+C r (u r)) (J (deriv φ r))
    let a := fun r => inner ℝ (K r (u r)) (φ r)-inner ℝ (w r) (C r (φ r))
    let l := fun r => inner ℝ (f r) (J (φ r))
    Integrable p (slab s t) ∧ Integrable a (slab s t) ∧ Integrable l (slab s t) ∧
      -(∫ r,p r ∂slab s t)+(∫ r,a r ∂slab s t)=
        (∫ r,l r ∂slab s t)+inner ℝ (M s x₀.ofLp.2+C s x₀.ofLp.1) (J (φ s))

theorem physical_tests_iff (J : V →L[ℝ] H) (K : ℝ → V →L[ℝ] V) (M : ℝ → H →L[ℝ] H)
    (C : ℝ → V →L[ℝ] H) {s t : ℝ} (st:s≤t) (cK : Continuous K) (cM : Continuous M)
    (cC : Continuous C) (x₀ : Phase V H) (f : TimeL2 H s t) (u : TimeL2 V s t) (w : TimeL2 H s t) :
    PhysicalTests J K M C x₀ f u w ↔ PhysicalPrimitive J K M C x₀ f u w := by
  let p := fun r => J.adjoint (M r (w r)+C r (u r))
  let p₀ := J.adjoint (M s x₀.ofLp.2+C s x₀.ofLp.1)
  let a := fun r => K r (u r)-(C r).adjoint (w r)
  let l := fun r => J.adjoint (f r)
  have iu := (Lp.memLp u).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have iw := (Lp.memLp w).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have iff' := (Lp.memLp f).integrable (by norm_num : (1:ENNReal) ≤ 2)
  have ip : Integrable p (slab s t) := J.adjoint.integrable_comp
    ((integrable_slab_eval _ cM iw).add (integrable_slab_eval _ cC iu))
  have ia : Integrable a (slab s t) := (integrable_slab_eval _ cK iu).sub
    (integrable_slab_eval _ (ContinuousLinearMap.adjoint.continuous.comp cC) iw)
  have il : Integrable l (slab s t) := J.adjoint.integrable_comp iff'
  unfold PhysicalTests PhysicalPrimitive
  apply and_congr Iff.rfl
  apply terminal_flux_pairing_iff st p a l p₀ ip ia il
    (fun r v => inner ℝ (M r (w r)+C r (u r)) (J v))
    (fun r v => inner ℝ (K r (u r)) v-inner ℝ (w r) (C r v))
    (fun r v => inner ℝ (f r) (J v))
    (fun v => inner ℝ (M s x₀.ofLp.2+C s x₀.ofLp.1) (J v))
  · intro r v; exact J.adjoint_inner_left v _
  · intro r v; exact (inner_sub_left _ _ _).trans (by rw [(C r).adjoint_inner_left])
  · intro r v; exact J.adjoint_inner_left v _
  · intro v; exact J.adjoint_inner_left v _

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed

attribute [local instance] Variational.weakDualNorm Variational.weakDualSpace
  Variational.waveFormNorm Variational.waveFormSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem contDiff_bilinOperator {a : ℝ → Form V} (ca : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (fun r => continuousLinearMapOfBilin (𝕜 := ℝ) (a r)) :=
  contDiff_const.clm_comp ca

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed

open TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Rough
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Shifted

attribute [local instance] Variational.weakDualNorm Variational.weakDualSpace
  Variational.waveFormNorm Variational.waveFormSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {s t : ℝ}


/-- The original spatial equations, including all moving tests and incoming
momentum, are exactly the two physical Bochner primitives. -/
theorem weak_iff_physical_primitives (M : Medium E n s t) (e : Fin n → E) (st : s≤t)
    (u₀ : energyDomain e) (w₀ : Pivot E) (f : TimeL2 (Pivot E) s t)
    (u : TimeL2 (energyDomain e) s t) (w : TimeL2 (Pivot E) s t) :
    IsWeak M e u₀ w₀ f u w ↔
      PhysicalPrimitive (value e) (fun r => continuousLinearMapOfBilin (𝕜 := ℝ) ((M.toMedium.forms e).stiffness r))
        (fun r => scale (M.rho r)) (fun r => cross e (M.sigma r)) (joined u₀ w₀) f u w := by
  have eq := physical_tests_iff (V:=energyDomain e) (H:=Pivot E) (value e)
    (fun r => continuousLinearMapOfBilin (𝕜 := ℝ) ((M.toMedium.forms e).stiffness r)) (fun r => scale (M.rho r))
    (fun r => cross e (M.sigma r)) st (contDiff_bilinOperator (M.toMedium.forms e).stiffness_c1).continuous
    (scale.continuous.comp M.trho.continuous) (cross_c1 M e).continuous (joined u₀ w₀) f u w
  refine Iff.trans ?_ eq
  unfold IsWeak PhysicalTests
  simp only [momentum,fluxPair,continuousLinearMapOfBilin_apply]

set_option maxHeartbeats 750000 in
/-- At zero shift the original mixed formulation classifies precisely the base
energy solutions. The primitive of the displacement and the base scalar
terminal tests are equivalent; this does not assume strong time traces. -/
theorem zero_shift_weak_iff (M : Medium E n s t) (e : Fin n → E) (st : s≤t)
    (hσ : ∀ r, M.sigma r=0) (u₀ : energyDomain e) (w₀ : Pivot E)
    (f : TimeL2 (Pivot E) s t) (u : TimeL2 (energyDomain e) s t) (w : TimeL2 (Pivot E) s t) :
    IsWeak M e u₀ w₀ f u w ↔ IsEnergySolution (M.toMedium.forms e) u₀ w₀ f u w := by
  have c0 (r : ℝ) : cross e (M.sigma r)=0 := by simp [hσ,cross]
  have mom (r : ℝ) (u' : energyDomain e) (w' z : Pivot E) :
      inner ℝ (momentum M e r u' w') z=(M.toMedium.forms e).mass r w' z := by
    simp only [momentum,c0,zero_apply,add_zero]
    rfl
  have fl (r : ℝ) (u' q : energyDomain e) (w':Pivot E) :
      fluxPair M e r u' w' q=(M.toMedium.forms e).stiffness r u' q := by simp [fluxPair,c0]
  constructor
  · rintro ⟨kin,bal⟩
    refine ⟨?_,fun φ dφ ht => by simpa only [mom,fl] using bal φ dφ ht⟩
    intro η z cη ht
    let φ := fun r => η r • z
    have cφ : ContDiff ℝ 1 φ := cη.smul contDiff_const
    have dφ (r : ℝ) : deriv φ r=deriv η r • z :=
      ((((contDiff_one_iff_deriv.mp cη).1 r).hasDerivAt).smul_const z).deriv
    have ip := (value e).integrable_comp ((Lp.memLp u).integrable (by norm_num))
    have iw := (Lp.memLp w).integrable (by norm_num : (1:ENNReal)≤2)
    have eq := (terminal_tests_iff_primitive st ip iw).mpr kin φ cφ (by simp [φ,ht])
    have p := integrable_inner_slab_test ip (contDiff_one_iff_deriv.mp cφ).2
    have q := integrable_inner_slab_test iw cφ.continuous
    simpa only [Function.comp_def,dφ,φ,real_inner_smul_right] using And.intro p (And.intro q eq)
  · intro old
    exact ⟨pivot_primitive_from_solution st old,fun φ dφ ht => by simpa only [mom,fl] using old.2 φ dφ ht⟩

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Shifted
