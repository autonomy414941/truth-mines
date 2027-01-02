/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingTotalGeodesy
public import TruthMines.Results.MyersPerryRigidity.GaugeContinuation
public import TruthMines.Results.MyersPerryRigidity.RegularSelection
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vacuum-general Ionescu-Klainerman gauge continuation and scalar-general
regular Carleman weight selection, independent of spherical boundary hypotheses. -/

@[expose] public noncomputable section
open Set Matrix Filter
open scoped ContDiff Topology Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedReslicing
open TruthMines.Results.MyersPerryRigidity
open TruthMines.Results.MyersPerryRigidity.Multiplier

namespace TruthMines.Results.BlackRingRigidity.RingGauge

section VacuumGauge
variable {m A : Sym2Field5} {W S V K B : Set Vec5} {Z L : VecField5}
  {w R : Scalar} {q p r : ℝ}

theorem vacuumPatch (v : SatisfiesEinsteinVacuum5 m W) (ho : IsOpen S) (hs : S ⊆ W) :
    Patch m S :=
  ⟨ho, fun i j => (v.smooth i j).mono hs,
    fun y hy => (v.lorentzian y (hs hy)).isSymm,
    fun y hy => (v.lorentzian y (hs hy)).det_neg.ne⟩

theorem killing_of_B_zero (v : SatisfiesEinsteinVacuum5 m W) (hs : S ⊆ W)
    (d : Gauge m S Z L A) {U : Set Vec5} (hv : U ⊆ S)
    (hb : ∀ x ∈ U, ∀ i j, ikDeformB5 m Z A x i j = 0) :
    IsKillingField5 Z m U := by
  intro x hx i j
  have t := lieDerivMetric5_eq_symm_ikDeformB5 (Z := Z) (A_aux := A) d.openSet
    (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne) (hv hx) (d.skew x (hv hx))
  rw [t.1 i j]
  simp [hb x hx]

theorem modifiedWave (v : SatisfiesEinsteinVacuum5 m W) (hs : S ⊆ W)
    (d : Gauge m S Z L A) (hk : IsCompact K) (hi : K ⊆ S)
    (c : Coefficients S m L) (j : Jets K w m Z L A) (a₀ q₀ r₀ t₀ : I) :
    Controlled K w (fun x => ∑ a : I, ∑ b : I, (m x)⁻¹ b a *
      covDeriv14_5 m (covDeriv13_5 m (ikModifiedCurvature5 m Z A)) x b a a₀ q₀ r₀ t₀) := by
  let B₀ := ikDeformB5 m Z A
  let P₀ := ikCurlP5 m Z A
  have hΓ (i a l : I) : Controlled K w (fun x =>
      covDeriv11_5 m B₀ x a i l + (1 / 2 : ℝ) * P₀ x i l a) :=
    (j.dB a i l).add ((j.P i l a).smul _)
  refine Controlled.rewrite (fun x hx =>
    ionescu_klainerman_modified_curvature_wave_equation v d.openSet hs
      d.field d.auxiliary d.skew (hi hx) a₀ q₀ r₀ t₀) ?_
  apply Controlled.add
  · refine Controlled.sum fun a => Controlled.sum fun b => ?_
    exact Controlled.mul_right hk hi
      ((Controlled.sum fun l => Controlled.mul_right hk hi (j.B b l) (c.inv l a)).add
       (Controlled.sum fun l => Controlled.mul_left hk hi (c.inv b l) (j.B a l)))
      ((c.ddR b a a₀ q₀ r₀ t₀).add (c.Q b a a₀ q₀ r₀ t₀))
  · refine Controlled.sum fun a => Controlled.sum fun b =>
      Controlled.mul_left hk hi (c.inv b a) ?_
    have pp := control_penrose hk hi (j.effective hk hi c) c.R b a a₀ q₀ r₀ t₀
    have a₁ := control_action hk hi
      (D := fun x i l => covDeriv11_5 m B₀ x b i l)
      (T := fun x i l n o => covDeriv13_5 m (riemann5 m) x a i l n o)
      (j.dB b) (c.dR a) a₀ q₀ r₀ t₀
    have a₂ := control_action hk hi
      (T := fun x i l n o => covDeriv14_5 m (covDeriv13_5 m (riemann5 m)) x b a i l n o)
      j.B (c.ddR b a) a₀ q₀ r₀ t₀
    have a₃ := control_connection_action hk hi
      (D := fun x i e l => covDeriv11_5 m B₀ x e i l + (1 / 2 : ℝ) * P₀ x i l e)
      hΓ c.dR b a a₀ q₀ r₀ t₀
    have a₄ := control_action hk hi
      (D := fun x i l => (1 / 2 : ℝ) * covDeriv12_5 m P₀ x b i l a)
      (fun i l => (j.dP b i l a).smul _) c.R a₀ q₀ r₀ t₀
    have a₅ := control_action hk hi
      (D := fun x i l => (1 / 2 : ℝ) * P₀ x i l a)
      (T := fun x i l n o => covDeriv13_5 m (riemann5 m) x b i l n o)
      (fun i l => (j.P i l a).smul _) (c.dR b) a₀ q₀ r₀ t₀
    exact (((((a₁.add a₂).sub a₃).sub a₄).sub a₅).sub pp.1).sub pp.2

theorem firstDerivativeTransport (v : SatisfiesEinsteinVacuum5 m W) (hs : S ⊆ W)
    (d : Gauge m S Z L A) (hk : IsCompact K) (hi : K ⊆ S)
    (c : Coefficients S m L) (j : Jets K w m Z L A) :
    (∀ a p q, Controlled K w (fun x => ∑ i : I,
      L x i * covDeriv2_11_5 m (ikDeformB5 m Z A) x i a p q)) ∧
    (∀ a p q, Controlled K w (fun x => ∑ i : I,
      L x i * covDeriv2_11_5 m (ikDeformBdot5 m Z L A) x i a p q)) ∧
    (∀ a p q r, Controlled K w (fun x => ∑ i : I,
      L x i * covDeriv2_12_5 m (ikCurlP5 m Z A) x i a p q r)) := by
  have eqs (x : Vec5) (hx : x ∈ K) :=
    ionescu_klainerman_first_deriv_transport_equations d.openSet
      (fun i k => (v.smooth i k).mono hs) d.field d.geodesics d.auxiliary
      (fun y hy => (v.lorentzian y (hs hy)).isSymm)
      (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne)
      d.affine d.transverse d.ode (hi hx)
  refine ⟨?_, ?_, ?_⟩
  · intro a p q
    refine Controlled.rewrite (fun x hx => (eqs x hx).1 a p q) ?_
    exact ((j.dBd a p q).sub
      (Controlled.sum fun i => Controlled.mul_left hk hi (c.dL a i) (j.dB i p q))).add
      (Controlled.sum fun i => Controlled.mul_left hk hi (c.dir i)
        ((Controlled.sum fun l => Controlled.mul_left hk hi (c.R p l i a) (j.B l q)).sub
          (Controlled.sum fun l => Controlled.mul_left hk hi (c.R l q i a) (j.B p l))))
  · intro a p q
    refine Controlled.rewrite (fun x hx => (eqs x hx).2.1 a p q) ?_
    refine Controlled.add (Controlled.sub (Controlled.sub ?_ ?_) ?_) ?_
    · refine Controlled.sum fun i => Controlled.sum fun k => ?_
      have act₁ := control_action hk hi
        (D := fun x s l => covDeriv11_5 m (ikDeformB5 m Z A) x a s l)
        (j.dB a) c.R p k i q
      have act₂ := control_action hk hi
        (T := fun x s l n o => covDeriv13_5 m (riemann5 m) x a s l n o)
        j.B (c.dR a) p k i q
      have de := j.effective hk hi c p k i q
      exact ((Controlled.mul_left hk hi ((c.dL a i).mul (c.dir k)) de).add
        (Controlled.mul_left hk hi ((c.dir i).mul (c.dL a k)) de)).add
        (Controlled.mul_left hk hi ((c.dir i).mul (c.dir k))
          (((j.dW a p k i q).sub act₁).sub act₂))
    · exact Controlled.smul 2 (Controlled.sum fun i =>
        (Controlled.mul_left hk hi (c.ddL a q i) (j.Bd p i)).add
        (Controlled.mul_left hk hi (c.dL q i) (j.dBd a p i)))
    · exact Controlled.sum fun i => Controlled.mul_left hk hi (c.dL a i) (j.dBd i p q)
    · exact Controlled.sum fun i => Controlled.mul_left hk hi (c.dir i)
        ((Controlled.sum fun l => Controlled.mul_left hk hi (c.R p l i a) (j.Bd l q)).sub
          (Controlled.sum fun l => Controlled.mul_left hk hi (c.R l q i a) (j.Bd p l)))
  · intro a p q r
    refine Controlled.half (Controlled.rewrite (fun x hx => (eqs x hx).2.2 a p q r) ?_)
    refine Controlled.add (Controlled.sub (Controlled.sub (Controlled.add ?_ ?_) ?_) ?_) ?_
    · exact Controlled.sum fun i =>
        (Controlled.mul_left hk hi (c.dL a i) (j.W p q i r)).add
        (Controlled.mul_left hk hi (c.dir i) (j.dW a p q i r))
    · refine Controlled.sum fun i => Controlled.sum fun l => ?_
      exact (Controlled.mul_left hk hi (c.dL a i)
        ((Controlled.mul_right hk hi (j.B l i) (c.R p q l r)).add
         (Controlled.mul_right hk hi (j.B l r) (c.R p q i l)))).add
        (Controlled.mul_left hk hi (c.dir i)
          ((((Controlled.mul_right hk hi (j.dB a l i) (c.R p q l r)).add
             (Controlled.mul_right hk hi (j.B l i) (c.dR a p q l r))).add
             (Controlled.mul_right hk hi (j.dB a l r) (c.R p q i l))).add
             (Controlled.mul_right hk hi (j.B l r) (c.dR a p q i l))))
    · exact Controlled.smul (1 / 2) (Controlled.sum fun i =>
        (Controlled.mul_left hk hi (c.ddL a r i) (j.P p q i)).add
        (Controlled.mul_left hk hi (c.dL r i) (j.dP a p q i)))
    · exact Controlled.smul (1 / 2) (Controlled.sum fun i =>
        Controlled.mul_left hk hi (c.dL a i) (j.dP i p q r))
    · exact Controlled.smul (1 / 2) (Controlled.sum fun i => Controlled.mul_left hk hi (c.dir i)
        (((Controlled.sum fun l => Controlled.mul_left hk hi (c.R p l i a) (j.P l q r)).sub
          (Controlled.sum fun l => Controlled.mul_left hk hi (c.R l q i a) (j.P p l r))).sub
          (Controlled.sum fun l => Controlled.mul_left hk hi (c.R l r i a) (j.P p q l))))

theorem flatFields (v : SatisfiesEinsteinVacuum5 m W) (hs : S ⊆ W)
    (d : Gauge m S Z L A) {H : Set Vec5} (hh : H ⊆ S)
    (hπ : ∀ i j, AmbientFlat5 S H (fun x => lieDerivMetric5 Z m x i j))
    (hA : ∀ i j, AmbientFlat5 S H (fun x => A x i j)) :
    (∀ i, AmbientFlat5 S H (waveField m Z A i)) ∧
    (∀ i, AmbientFlat5 S H (transportField m Z L A i)) := by
  have sm := fun i j => (v.smooth i j).mono hs
  have hd := fun x (hx : x ∈ S) => (v.lorentzian x (hs hx)).det_neg.ne
  have Γ := contDiffOn_christoffel5 d.openSet sm hd
  obtain ⟨hb, hbd, hp, hw⟩ := ik_tensors_flat5 d.openSet hh sm d.field d.geodesics
    (fun x hx => (v.lorentzian x (hs hx)).isSymm) hd hπ hA
  refine ⟨fun i => hw i.1 i.2.1 i.2.2.1 i.2.2.2, ?_⟩
  rintro ⟨_ | a, (⟨i, j⟩ | (⟨i, j⟩ | ⟨i, j, k⟩))⟩
  · exact hb i j
  · exact hbd i j
  · exact hp i j k
  · exact flat_covDeriv11_5 d.openSet hh Γ hb a i j
  · exact flat_covDeriv11_5 d.openSet hh Γ hbd a i j
  · exact flat_covDeriv12_5 d.openSet hh Γ hp a i j k

theorem smoothFields (v : SatisfiesEinsteinVacuum5 m W) (hs : S ⊆ W)
    (d : Gauge m S Z L A) :
    (∀ i, ContDiffOn ℝ ∞ (waveField m Z A i) S) ∧
    (∀ i, ContDiffOn ℝ ∞ (transportField m Z L A i) S) := by
  have sm := fun i j => (v.smooth i j).mono hs
  have dz := smoothComponent5 d.field
  have hπ (i j : I) : ContDiffOn ℝ ∞ (fun x => lieDerivMetric5 Z m x i j) S :=
    ((ContDiffOn.sum fun k _ => (dz k).mul
      (contDiffOn_pderiv5_of_isOpen d.openSet (sm i j) k)).add
      (ContDiffOn.sum fun k _ => (sm k j).mul
        (contDiffOn_pderiv5_of_isOpen d.openSet (dz k) i))).add
      (ContDiffOn.sum fun k _ => (sm i k).mul
        (contDiffOn_pderiv5_of_isOpen d.openSet (dz k) j))
  obtain ⟨hw, hb⟩ := flatFields v hs d (empty_subset S)
    (fun i j => ⟨hπ i j, by simp⟩) (fun i j => ⟨d.auxiliary i j, by simp⟩)
  exact ⟨fun i => (hw i).1, fun i => (hb i).1⟩

theorem ordinaryTransport (v : SatisfiesEinsteinVacuum5 m W) (hs : S ⊆ W)
    (d : Gauge m S Z L A) (hk : IsCompact K) (hi : K ⊆ S)
    (c : Coefficients S m L) (j : Jets K w m Z L A) (i : TransportSlot) :
    Controlled K w (along L (transportField m Z L A i)) := by
  have eqs := ionescu_klainerman_transport_equations d.openSet
    (fun i k => (v.smooth i k).mono hs) d.field d.geodesics d.auxiliary
    (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne)
    d.affine d.transverse d.ode
  obtain ⟨hB, hBd, hP⟩ := firstDerivativeTransport v hs d hk hi c j
  rcases i with ⟨_ | a, (⟨p, q⟩ | (⟨p, q⟩ | ⟨p, q, r⟩))⟩
  · exact along11 hk hi c j.B p q (j.Bd p q)
  · refine along11 hk hi c j.Bd p q ?_
    refine Controlled.rewrite (fun x hx =>
      eq_sub_of_add_eq (eqs.2.2.1 x (hi hx) p q)) ?_
    exact (Controlled.sum fun i => Controlled.sum fun l => Controlled.mul_left hk hi
      ((c.dir i).mul (c.dir l)) (j.effective hk hi c p l i q)).sub
      ((Controlled.sum fun i => Controlled.mul_left hk hi (c.dL q i) (j.Bd p i)).smul 2)
  · refine along12 hk hi c j.P p q r (Controlled.half ?_)
    refine Controlled.rewrite (fun x hx => eq_sub_of_add_eq (eqs.2.2.2 x (hi hx) p q r)) ?_
    exact ((Controlled.sum fun i => Controlled.mul_left hk hi (c.dir i) (j.W p q i r)).add
      (Controlled.sum fun i => Controlled.sum fun l => Controlled.mul_left hk hi (c.dir i)
        ((Controlled.mul_right hk hi (j.B l i) (c.R p q l r)).add
         (Controlled.mul_right hk hi (j.B l r) (c.R p q i l))))).sub
      ((Controlled.sum fun i => Controlled.mul_left hk hi (c.dL r i) (j.P p q i)).smul (1 / 2))
  · exact along12 hk hi c
      (P := fun x u e l => covDeriv11_5 m (ikDeformB5 m Z A) x e u l)
      (fun u e l => j.dB e u l) p a q (hB a p q)
  · exact along12 hk hi c
      (P := fun x u e l => covDeriv11_5 m (ikDeformBdot5 m Z L A) x e u l)
      (fun u e l => j.dBd e u l) p a q (hBd a p q)
  · exact along13 hk hi c
      (T := fun x u e l n => covDeriv12_5 m (ikCurlP5 m Z A) x e u l n)
      (fun u e l n => j.dP e u l n) p a q r (hP a p q r)

theorem compactEstimate (v : SatisfiesEinsteinVacuum5 m W) (hs : S ⊆ W)
    (d : Gauge m S Z L A) (hk : IsCompact K) (hi : K ⊆ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      (∑ j : WaveSlot, |scalarBox m (waveField m Z A j) x|) +
      (∑ i : TransportSlot, |along L (transportField m Z L A i) x|) ≤
      C * envelope m Z L A x := by
  have c := coefficients d.openSet (fun i k => (v.smooth i k).mono hs)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne) d.geodesics
  have j := envelope_jets (Z := Z) (A := A) hk hi c
  have hw := (smoothFields v hs d).1
  have wav (i : WaveSlot) :
      Controlled K (envelope m Z L A) (scalarBox m (waveField m Z A i)) := by
    rcases i with ⟨p, q, r, t⟩
    exact scalar_of_covariant_wave hk hi d.openSet c j
      (fun a b e f => hw (a, b, e, f)) p q r t (modifiedWave v hs d hk hi c j p q r t)
  have tr := ordinaryTransport v hs d hk hi c j
  obtain ⟨C, hC, hbound⟩ := (Controlled.sum_abs wav).add (Controlled.sum_abs tr)
  exact ⟨C, hC, fun x hx => (le_abs_self _).trans (hbound x hx)⟩

theorem stationaryFields (hm : TimeInvariant V m) (d : Gauge m V Z L A)
    (hz : stationaryOn Z V) (hl : stationaryOn L V) (ha : TimeInvariant V A) :
    (∀ i, TimeInvariant V (waveField m Z A i)) ∧
    (∀ i j, TimeInvariant V (pderiv5 j (waveField m Z A i))) ∧
    (∀ i, TimeInvariant V (transportField m Z L A i)) := by
  have hw := hm.curvatureField hz ha d.openSet
  exact ⟨hw, fun i => (hw i).pd d.openSet, hm.transportFields hz hl ha d.openSet⟩

theorem tests (v : SatisfiesEinsteinVacuum5 m W) (hi : V ⊆ W) (hm : TimeInvariant V m)
    (d : Gauge m V Z L A) (hz : stationaryOn Z V) (hl : stationaryOn L V)
    (ha : TimeInvariant V A) :
    (Components.ofGauge m Z L A).every (fun u => ContDiffOn ℝ ∞ u V ∧ TimeInvariant V u) := by
  obtain ⟨hw, ht⟩ := smoothFields v hi d
  obtain ⟨hw', _, ht'⟩ := stationaryFields hm d hz hl ha
  exact ⟨fun i => ⟨hw i, hw' i⟩, fun i => ⟨ht i, ht' i⟩⟩

theorem source_bound {F : Components} (v : SatisfiesEinsteinVacuum5 m W) (hi : V ⊆ W)
    (d : Gauge m V Z L A) (hk : IsCompact K) (hv : K ⊆ V) {U₀ : Set Vec5} (ho : IsOpen U₀)
    (hw : ∀ i, EqOn (F.wave i) (waveField m Z A i) U₀)
    (ht : ∀ i, EqOn (F.drift i) (transportField m Z L A i) U₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, x ∈ U₀ → F.source m L x ≤ C * F.size x ^ 2 := by
  obtain ⟨C, _, he⟩ := compactEstimate v hi d hk hv
  refine ⟨C ^ 2, sq_nonneg _, fun x hx hu => ?_⟩
  have hp (i : WaveSlot) (j : I) := pd_congr ho hu (hw i) j
  have hs : F.size x = envelope m Z L A x := by
    simp only [Components.size, envelope, fun i => hw i hu, fun i => ht i hu, hp]
  let W₀ := fun i => scalarBox m (F.wave i) x
  let B₀ := fun i => along L (F.drift i) x
  have ha : (∑ i, |W₀ i|) + ∑ i, |B₀ i| ≤ C * F.size x := by
    have hw' (i : WaveSlot) := box_congr ho hu (hw i) m
    have ht' (i : TransportSlot) (j : I) := pd_congr ho hu (ht i) j
    simpa only [W₀, B₀, hs, hw', along, ht'] using
      (show (∑ i, |scalarBox m (waveField m Z A i) x|) +
        ∑ i, |along L (transportField m Z L A i) x| ≤
        C * envelope m Z L A x from he x hx)
  rw [← mul_pow]
  refine (add_le_add (Components.squares_le W₀) (Components.squares_le B₀)).trans
    (le_trans ?_ (pow_le_pow_left₀ (by positivity) ha 2))
  nlinarith [mul_nonneg (show 0 ≤ ∑ i, |W₀ i| by positivity)
    (show 0 ≤ ∑ i, |B₀ i| by positivity)]

theorem propagate (v : SatisfiesEinsteinVacuum5 m W) (hi : V ⊆ W) (hm : TimeInvariant V m)
    (d : Gauge m V Z L A) (hv : ∀ t, MapsTo (translate t) V V)
    (hz : stationaryOn Z V) (hl : stationaryOn L V) (ha : TimeInvariant V A)
    (hR : ContDiffOn ℝ ∞ R V) (ht : TimeInvariant V R)
    (hk : IsCompact K) (hkv : K ⊆ V) (hp : p < r)
    (hK : ∀ x ∈ strip V R q r, x 0 = 0 → x ∈ K)
    (he : ((Components.ofGauge m Z L A).cutoff R p r).unboundedEstimates
      m (strip V R q r) (strip V R q p) R L) :
    IsKillingField5 Z m (strip V R q p) := by
  let F := (Components.ofGauge m Z L A).cutoff R p r
  have H := vacuumPatch v d.openSet hi
  have Hs : (Components.ofGauge m Z L A).Smooth V := by
    obtain ⟨hw, ht'⟩ := smoothFields v hi d
    exact ⟨hw, ht'⟩
  have ho := strip.isOpen H hR q p
  have h₁ (i) : EqOn (F.wave i) (waveField m Z A i) (strip V R q p) := by
    intro x hx
    simp only [F, Components.cutoff, Components.ofGauge, inner_one hp hx.2.2, one_mul]
  have h₂ (i) : EqOn (F.drift i) (transportField m Z L A i) (strip V R q p) := by
    intro x hx
    simp only [F, Components.cutoff, Components.ofGauge, inner_one hp hx.2.2, one_mul]
  have hb := source_bound v hi d hk hkv ho h₁ h₂
  have hsub : strip V R q p ⊆ strip V R q r :=
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hp⟩
  have hh := Components.vanish H hk hkv (strip.isOpen H hR q r) (fun _ hx => hx.1)
    ho hsub hK hR d.geodesics (Hs.cutoff hR p r) hb he
  apply killing_of_B_zero v hi d (fun _ hx => hx.1)
  intro x hx i j
  let I₀ : TransportSlot := (none, .inl (i, j))
  have hX : embed04CLM (spatialProj45CLM x) ∈ strip V R q p := by
    rw [Optics.embed_spatial]
    exact strip.stable ht hv _ hx
  have ht' := (stationaryFields hm d hz hl ha).2.2 I₀
  have he' := Components.drift_zero (hh _ hX) I₀
  change F.drift I₀ (embed04CLM (spatialProj45CLM x)) = 0 at he'
  rw [h₂ I₀ hX, Optics.embed_spatial, ht' x hx.1] at he'
  exact he'

theorem zero_known (v : SatisfiesEinsteinVacuum5 m W) (hi : V ⊆ W)
    (d : Gauge m V Z L A) (ho : IsOpen B) (hb : B ⊆ V)
    (hk : IsKillingField5 Z m B) (ha : ∀ x ∈ B, A x = 0) :
    (Components.ofGauge m Z L A).every (fun u => ∀ x ∈ B, u x = 0) := by
  obtain ⟨hw, ht⟩ := flatFields v (hb.trans hi) (d.restrict ho hb) (Subset.refl B)
    (fun i j => open_flat ho (fun x hx => hk x hx i j))
    (fun i j => open_flat ho (fun x hx => by simp [ha x hx]))
  exact ⟨fun i x hx => (hw i).2 x hx [], fun i x hx => (ht i).2 x hx []⟩

theorem every_on_known (v : SatisfiesEinsteinVacuum5 m W) (hi : V ⊆ W) (hm : TimeInvariant V m)
    (d : Gauge m V Z L A) (hz : stationaryOn Z V)
    (hl : stationaryOn L V) (ha : TimeInvariant V A)
    (ho : IsOpen B) (hb : B ⊆ V)
    (hk : IsKillingField5 Z m B) (hB : ∀ x ∈ B, A x = 0) :
    (Components.ofGauge m Z L A).every
      (fun u => (ContDiffOn ℝ ∞ u V ∧ TimeInvariant V u) ∧ ∀ x ∈ B, u x = 0) := by
  obtain ⟨hw, ht⟩ := tests v hi hm d hz hl ha
  obtain ⟨hw', ht'⟩ := zero_known v hi d ho hb hk hB
  exact ⟨fun i => ⟨hw i, hw' i⟩, fun i => ⟨ht i, ht' i⟩⟩

theorem regular_propagate (v : SatisfiesEinsteinVacuum5 m W) (hi : V ⊆ W)
    (hm : TimeInvariant V m) (d : Gauge m V Z L A) (hv : ∀ t, MapsTo (translate t) V V)
    (hz : stationaryOn Z V) (hl : stationaryOn L V) (ha : TimeInvariant V A)
    (hR : ContDiffOn ℝ ∞ R V) (ht : TimeInvariant V R)
    (hk : IsCompact K) (hne : K.Nonempty) (hkv : K ⊆ V) (hq : q < p) (hp : p < r)
    (hK : ∀ x ∈ strip V R q r, x 0 = 0 → x ∈ K)
    (hd : ∀ x ∈ K, 0 < along L R x)
    (ho : IsOpen B) (hb : B ⊆ V) (hb' : ∀ x ∈ K, R x ≤ q → x ∈ B)
    (hZ : IsKillingField5 Z m B) (hB : ∀ x ∈ B, A x = 0)
    {γ : Scalar} {β c : ℝ} (hg : ContDiffOn ℝ ∞ γ V)
    (htg : TimeInvariant V γ) (hβ : 0 < β) (hc : 0 < c)
    (hchoice : ∀ x ∈ K, 0 < Regular.cubic m R γ β x ∧
      ∀ l : ℝ, 0 ≤ l → ∀ u : Scalar, pderiv5 0 u x = 0 →
        Regular.sigma R β l x * (c * ‖vector m u x‖ ^ 2) ≤
          principal m R (Regular.sigma R β l) (Regular.mu R γ β l) u x) :
    IsKillingField5 Z m (strip V R q p) := by
  have H := vacuumPatch v d.openSet hi
  apply propagate v hi hm d hv hz hl ha hR ht hk hkv hp hK
  apply Regular.unbounded H hm hk hne hkv hR ht hg htg hβ hc
    hchoice d.geodesics hl hd q p r hq hp hK
  apply Components.cut_every (every_on_known v hi hm d hz hl ha ho hb hZ hB)
  rintro u ⟨⟨hu, htu⟩, he⟩
  refine ⟨(smooth_outerCut hR p r).mul hu, ?_, ?_⟩
  · intro x hx t
    simp only [outerCut, ht x hx.1 t, htu x hx.1 t]
  · intro x hx he'
    rcases he' with hq' | hr'
    · filter_upwards [ho.mem_nhds (hb' x hx hq')] with y hy
      exact mul_eq_zero_of_right _ (he y hy)
    · filter_upwards [outer_zero H hR hp (hkv hx) hr'] with y hy
      exact mul_eq_zero_of_left hy _

end VacuumGauge

section ScalarRegularSelection
open Separation
variable {m : Sym2Field5} {R : Scalar} {x : Vec5} {U K : Set Vec5} {γ : Vec5 → ℝ}

def scalarPenalty (R : Scalar) (m : Sym2Field5) (x X : Vec5) : ℝ :=
  (fderiv ℝ R x X) ^ 2 + (bilinForm5 (m x) X (basisVec5 0)) ^ 2

def scalarHessForm (R : Scalar) (m : Sym2Field5) (x X : Vec5) : ℝ :=
  ∑ i, ∑ j, X i * X j * Hess m R x i j

def scalarRegularForm (R : Scalar) (m : Sym2Field5) (x : Vec5) (γ β : ℝ) (X : Vec5) : ℝ :=
  -4 * scalarHessForm R m x X + 2 * γ * quadForm5 (m x) X + 4 * β * scalarPenalty R m x X

theorem scalar_penalty_lines (R : Scalar) (m : Sym2Field5) (x : Vec5) :
    OnLines (scalarPenalty R m x) := by
  let T := fun v => bilinForm5 (m x) v (basisVec5 0)
  intro u v
  have ht (t : ℝ) : T (u + t • v) = T u + t * T v := by
    unfold T bilinForm5
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  refine ⟨fderiv ℝ R x u * fderiv ℝ R x v + T u * T v, fun t => ?_⟩
  unfold scalarPenalty
  rw [map_add, map_smul, smul_eq_mul]
  unfold T at ht ⊢
  rw [ht]
  ring

theorem scalar_hess_lines (R : Scalar) (m : Sym2Field5) (x : Vec5) :
    OnLines (fun X => -4 * scalarHessForm R m x X) := by
  intro u v
  refine ⟨∑ i, ∑ j, -2 * (u i * v j + v i * u j) * Hess m R x i j, fun t => ?_⟩
  dsimp only [scalarHessForm]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem scalar_separation (h : strictScalarLevel m R x) :
    ∃ γ β c : ℝ, 0 < β ∧ 0 < c ∧ ∀ b : ℝ, β ≤ b → ∀ X : Vec5,
      c * ‖X‖ ^ 2 ≤ scalarRegularForm R m x γ b X := by
  have hn (v) : 0 ≤ scalarPenalty R m x v := by unfold scalarPenalty; positivity
  have hp (v) (hv : v ≠ 0) (hq : quadForm5 (m x) v = 0) (he : scalarPenalty R m x v = 0) :
      0 < -4 * scalarHessForm R m x v := by
    unfold scalarPenalty at he
    have ht : bilinForm5 (m x) v (basisVec5 0) = 0 := by
      nlinarith [sq_nonneg (fderiv ℝ R x v)]
    have hr : fderiv ℝ R x v = 0 := by rw [ht] at he; nlinarith
    exact mul_pos_of_neg_of_neg (by norm_num) (h.2 v hv hq ht hr)
  obtain ⟨t, N, c, _, hc, hb⟩ := separate (by unfold scalarHessForm; fun_prop)
    (by unfold quadForm5 bilinForm5; fun_prop) (by unfold scalarPenalty bilinForm5; fun_prop)
    (scalar_hess_lines R m x) (metric_lines (m x)) (scalar_penalty_lines R m x) hn hp
  refine ⟨t / 2, N / 4, c, by positivity, hc, fun b hβ X => ?_⟩
  unfold scalarRegularForm
  linarith [hb X, mul_le_mul_of_nonneg_right hβ (hn X)]

theorem scalar_regular_principal (h : Patch m U) (hx : x ∈ U) (hr : ContDiffOn ℝ ∞ R U)
    (γ v : Scalar) (β l : ℝ) (ht : pderiv5 0 v x = 0) :
    principal m R (Regular.sigma R β l) (Regular.mu R γ β l) v x =
      Regular.sigma R β l x * scalarRegularForm R m x (γ x) β (vector m v x) := by
  rw [Regular.principal_eq h hx hr]
  unfold scalarRegularForm scalarPenalty
  rw [square_vector h hx, pair_vector, pair_symm h hx v R, recover h hx]
  have hz : fderiv ℝ v x (basisVec5 0) = 0 := ht
  rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero]
  rfl

theorem scalarRegularForm_mono (R : Scalar) (m : Sym2Field5) (x : Vec5) (γ : ℝ) {a b : ℝ}
    (hb : a ≤ b) (X : Vec5) :
    scalarRegularForm R m x γ a X ≤ scalarRegularForm R m x γ b X := by
  have ht : 0 ≤ scalarPenalty R m x X := by unfold scalarPenalty; positivity
  unfold scalarRegularForm
  gcongr

theorem scalarRegularForm_scale (R : Scalar) (m : Sym2Field5) (x : Vec5) (γ β t : ℝ) (X : Vec5) :
    scalarRegularForm R m x γ β (t • X) = t ^ 2 * scalarRegularForm R m x γ β X :=
  (((scalar_hess_lines R m x).add (metric_lines (m x)) (2 * γ)).add
    (scalar_penalty_lines R m x) (4 * β)).scale t X

private theorem cont_sum_fin (s : Finset I) {f : I → Vec5 × Vec5 → ℝ} {p : Vec5 × Vec5}
    (hf : ∀ i ∈ s, ContinuousAt (f i) p) :
    ContinuousAt (fun z => ∑ i ∈ s, f i z) p := by
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj)))

theorem continuous_scalarRegularForm (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hc : Continuous γ) (β : ℝ) {p : Vec5 × Vec5} (hx : p.1 ∈ U) :
    ContinuousAt (fun z : Vec5 × Vec5 => scalarRegularForm R m z.1 (γ z.1) β z.2) p := by
  have ht (i j) : ContinuousAt (fun z : Vec5 × Vec5 => Hess m R z.1 i j) p :=
    ((cd_hess h hr i j).continuousOn.continuousAt (h.ho.mem_nhds hx)).comp
      continuous_fst.continuousAt
  have hg (i j) : ContinuousAt (fun z : Vec5 × Vec5 => m z.1 i j) p :=
    ((h.hg i j).continuousOn.continuousAt (h.ho.mem_nhds hx)).comp continuous_fst.continuousAt
  have hd : ContinuousAt (fun z : Vec5 × Vec5 => fderiv ℝ R z.1) p :=
    ((show ContDiffOn ℝ ∞ (fderiv ℝ R) U from hr.fderiv_of_isOpen h.ho (by simp)).continuousOn.continuousAt
      (h.ho.mem_nhds hx)).comp continuous_fst.continuousAt
  unfold scalarRegularForm scalarHessForm scalarPenalty quadForm5 bilinForm5
  have hX (i : I) : ContinuousAt (fun z : Vec5 × Vec5 => z.2 i) p :=
    (proj5CLM i).continuous.continuousAt.comp continuous_snd.continuousAt
  have ht₁ := hd.clm_apply continuous_snd.continuousAt
  have hγ : ContinuousAt (fun z : Vec5 × Vec5 => γ z.1) p := (hc.comp continuous_fst).continuousAt
  exact ((continuousAt_const.mul (cont_sum_fin Finset.univ (fun i _ =>
    cont_sum_fin Finset.univ fun j _ => ((hX i).mul (hX j)).mul (ht i j)))).add
      ((continuousAt_const.mul hγ).mul (cont_sum_fin Finset.univ fun i _ =>
        cont_sum_fin Finset.univ fun j _ => ((hg i j).mul (hX i)).mul (hX j)))).add
    (continuousAt_const.mul ((ht₁.pow 2).add
      ((cont_sum_fin Finset.univ fun i _ => cont_sum_fin Finset.univ fun j _ =>
        ((hg i j).mul (hX i)).mul continuousAt_const).pow 2)))

private def unitSphere5 := Metric.sphere (0 : Vec5) 1

private theorem compact_unitSphere5 : IsCompact unitSphere5 := isCompact_sphere _ _

private def scalarAdmissible (R : Scalar) (m : Sym2Field5) (K : Set Vec5) (x : Vec5) : Set ℝ :=
  {a | x ∈ K → ∃ b, ∀ X ∈ unitSphere5, 0 < scalarRegularForm R m x a b X}

private theorem convex_scalarAdmissible (R : Scalar) (m : Sym2Field5) (K : Set Vec5) (x : Vec5) :
    Convex ℝ (scalarAdmissible R m K x) := by
  intro a ha d hd u v hu hv huv hx
  obtain ⟨b, hb⟩ := ha hx
  obtain ⟨c, hc⟩ := hd hx
  refine ⟨u * b + v * c, fun X hX => ?_⟩
  have he : scalarRegularForm R m x (u • a + v • d) (u * b + v * c) X =
      u * scalarRegularForm R m x a b X + v * scalarRegularForm R m x d c X := by
    simp only [smul_eq_mul, scalarRegularForm]
    linear_combination 4 * scalarHessForm R m x X * huv
  rw [he]
  rcases hu.eq_or_lt with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hu (hb X hX).le) (mul_pos (by linarith) (hc X hX))
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hb X hX)) (mul_nonneg hv (hc X hX).le)

private theorem open_scalarForms (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hc : Continuous γ) (b c : ℝ) :
    IsOpen {p : Vec5 × Vec5 | p.1 ∈ U ∧ c < scalarRegularForm R m p.1 (γ p.1) b p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact inter_mem ((h.ho.preimage continuous_fst).mem_nhds hp.1)
    ((continuous_scalarRegularForm h hr hc b hp.1).eventually (Ioi_mem_nhds hp.2))

private theorem local_scalarConstant (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hk : IsCompact K) (hi : K ⊆ U) (hs : ∀ x ∈ K, strictScalarLevel m R x)
    (x : Vec5) : ∃ a : ℝ, ∀ᶠ y in 𝓝 x, a ∈ scalarAdmissible R m K y := by
  by_cases hx : x ∈ K
  · obtain ⟨a, b, c, _, hc, hb⟩ := scalar_separation (hs x hx)
    have hi' : {x} ×ˢ unitSphere5 ⊆ {p : Vec5 × Vec5 | p.1 ∈ U ∧
        0 < scalarRegularForm R m p.1 a b p.2} := by
      rintro ⟨y, X⟩ ⟨hy, hX⟩
      obtain rfl : y = x := hy
      refine ⟨hi hx, lt_of_lt_of_le ?_ (hb _ le_rfl X)⟩
      have hnorm : ‖X‖ = 1 := by simpa [unitSphere5] using hX
      simpa [hnorm] using hc
    obtain ⟨V, W, hV, _, hxV, hW, hw⟩ := generalized_tube_lemma isCompact_singleton
      compact_unitSphere5 (open_scalarForms h hr (continuous_const (y := a)) b 0) hi'
    refine ⟨a, ?_⟩
    filter_upwards [hV.mem_nhds (hxV (mem_singleton x))] with y hy
    exact fun _ => ⟨b, fun X hX => (hw (show (y, X) ∈ V ×ˢ W from ⟨hy, hW hX⟩)).2⟩
  · refine ⟨0, ?_⟩
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact fun h' => (hy h').elim

private theorem smooth_scalarParameter (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hk : IsCompact K) (hi : K ⊆ U) (ht : ∀ x ∈ K, x 0 = 0)
    (hs : ∀ x ∈ K, strictScalarLevel m R x) :
    ∃ a : Vec5 → ℝ, ContDiff ℝ ∞ a ∧ (∀ x t, a (translate t x) = a x) ∧
      ∀ x ∈ K, a x ∈ scalarAdmissible R m K x := by
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (𝓘(ℝ, Vec5)) (n := ⊤) (convex_scalarAdmissible R m K) (local_scalarConstant h hr hk hi hs)
  have hd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp f.contMDiff
  let P := fun x : Vec5 => x - x 0 • basisVec5 0
  have hP : ContDiff ℝ ∞ P :=
    contDiff_id.sub ((proj5CLM 0).contDiff.smul contDiff_const)
  refine ⟨f ∘ P, hd.comp hP, fun x t => ?_, fun x hx => ?_⟩
  · have he : P (translate t x) = P x := by
      have hb : basisVec5 0 0 = 1 := by simp [basisVec5]
      simp only [P, translate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb, mul_one, add_smul]
      abel
    exact congrArg f he
  · simpa [P, ht x hx] using hf x

private def scalarFeasible (R : Scalar) (m : Sym2Field5) (U : Set Vec5) (γ : Scalar) (b c : ℝ) :
    Set (Vec5 × Vec5) :=
  {p | p.1 ∈ U ∧ c < scalarRegularForm R m p.1 (γ p.1) b p.2} ∩
    {p | p.1 ∈ U ∧ 0 < Regular.cubic m R γ b p.1}

private theorem open_scalarFeasible (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hc : ContDiff ℝ ∞ γ) (b c : ℝ) : IsOpen (scalarFeasible R m U γ b c) := by
  refine (open_scalarForms h hr hc.continuous b c).inter ?_
  have hF := cd_pair h hr hr
  have hA : ContDiffOn ℝ ∞ (Regular.cubic m R γ b) U :=
    ((contDiffOn_const.mul (hF.pow 2)).sub
      ((contDiffOn_const.mul hc.contDiffOn).mul hF)).sub (contDiffOn_const.mul (cd_pair h hr hF))
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hd : ContinuousAt (fun q : Vec5 × Vec5 => Regular.cubic m R γ b q.1) p :=
    (hA.continuousOn.continuousAt (h.ho.mem_nhds hp.1)).comp continuous_fst.continuousAt
  exact inter_mem ((h.ho.preimage continuous_fst).mem_nhds hp.1)
    (hd.eventually (Ioi_mem_nhds hp.2))

private theorem scalarFeasible_mono {a b c : ℝ} (hle : a ≤ b) :
    scalarFeasible R m U γ a c ⊆ scalarFeasible R m U γ b c := by
  intro p hp
  refine ⟨⟨hp.1.1, hp.1.2.trans_le (scalarRegularForm_mono R m _ _ hle _)⟩,
    hp.2.1, hp.2.2.trans_le ?_⟩
  unfold Regular.cubic
  gcongr

private theorem one_scalarParameter (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hk : IsCompact K) (hi : K ⊆ U) (hs : ∀ x ∈ K, strictScalarLevel m R x)
    (hc : ContDiff ℝ ∞ γ) (hg : ∀ x ∈ K, γ x ∈ scalarAdmissible R m K x) :
    ∃ b : ℝ, 0 < b ∧ K ×ˢ unitSphere5 ⊆ scalarFeasible R m U γ b 0 := by
  have hcover : K ×ˢ unitSphere5 ⊆ ⋃ b, scalarFeasible R m U γ b 0 := by
    rintro ⟨x, X⟩ ⟨hx, hX⟩
    obtain ⟨a, ha⟩ := hg x hx hx
    let F := pair m R R
    have hf : 0 < F x := (hs x hx).1
    let D := 2 * γ x * F x + 2 * pair m R F x
    let b := max a (D / (4 * F x ^ 2) + 1)
    have hb : D / (4 * F x ^ 2) < b := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have ht := (div_lt_iff₀ (by positivity : 0 < 4 * F x ^ 2)).mp hb
    refine mem_iUnion.mpr ⟨b, ⟨hi hx, (ha _ hX).trans_le
      (scalarRegularForm_mono R m _ _ (show a ≤ b from le_max_left _ _) _)⟩, hi hx, ?_⟩
    change 0 < 4 * b * F x ^ 2 - 2 * γ x * F x - 2 * pair m R F x
    unfold D at ht
    linarith
  obtain ⟨F, hF⟩ := (hk.prod compact_unitSphere5).elim_finite_subcover _
    (fun b => open_scalarFeasible h hr hc b 0) hcover
  refine ⟨_, zero_lt_one.trans_le ((insert 1 F).le_max' 1 (Finset.mem_insert_self _ _)), ?_⟩
  intro p hp
  obtain ⟨b, hb⟩ := mem_iUnion.mp (hF hp)
  obtain ⟨hbF, hpb⟩ := mem_iUnion.mp hb
  exact scalarFeasible_mono ((insert 1 F).le_max' b (Finset.mem_insert_of_mem hbF)) hpb

private theorem all_scalarDirections {a b c : ℝ}
    (ht : ∀ X ∈ unitSphere5, c < scalarRegularForm R m x a b X) (X : Vec5) :
    c * ‖X‖ ^ 2 ≤ scalarRegularForm R m x a b X := by
  by_cases hx : X = 0
  · have he := scalarRegularForm_scale R m x a b 0 X
    simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at he
    simp [hx, he]
  have hX : ‖X‖⁻¹ • X ∈ unitSphere5 := by
    rw [unitSphere5, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
  have hb := ht _ hX
  rw [scalarRegularForm_scale, inv_pow, ← div_eq_inv_mul] at hb
  exact ((lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp hb).le

theorem scalar_regular_selection (h : Patch m U) (hr : ContDiffOn ℝ ∞ R U)
    (hk : IsCompact K) (hne : K.Nonempty) (hi : K ⊆ U) (ht : ∀ x ∈ K, x 0 = 0)
    (hs : ∀ x ∈ K, strictScalarLevel m R x) :
    ∃ (γ : Scalar) (β c : ℝ) (V : Set Vec5), ContDiff ℝ ∞ γ ∧
      (∀ x t, γ (translate t x) = γ x) ∧ 0 < β ∧ 0 < c ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ x ∈ V, 0 < Regular.cubic m R γ β x ∧
        ∀ (l : ℝ), 0 ≤ l → ∀ (v : Scalar), pderiv5 0 v x = 0 →
          Regular.sigma R β l x * (c * ‖vector m v x‖ ^ 2) ≤
            principal m R (Regular.sigma R β l) (Regular.mu R γ β l) v x := by
  obtain ⟨γ, hg, hT, ha⟩ := smooth_scalarParameter h hr hk hi ht hs
  obtain ⟨b, hb, hP⟩ := one_scalarParameter h hr hk hi hs hg ha
  have hd : unitSphere5.Nonempty := by
    refine ⟨basisVec5 0, ?_⟩
    simp [unitSphere5, basisVec5]
  let F := fun p : Vec5 × Vec5 => scalarRegularForm R m p.1 (γ p.1) b p.2
  have hm : ContinuousOn F (K ×ˢ unitSphere5) :=
    fun _ hp => (continuous_scalarRegularForm h hr hg.continuous b (hi hp.1)).continuousWithinAt
  obtain ⟨p, hp, hmin⟩ := (hk.prod compact_unitSphere5).exists_isMinOn (hne.prod hd) hm
  have hc : 0 < F p := (hP hp).1.2
  have hsub : K ×ˢ unitSphere5 ⊆ scalarFeasible R m U γ b (F p / 2) :=
    fun _ hy => ⟨⟨(hP hy).1.1, (half_lt_self hc).trans_le (hmin hy)⟩, (hP hy).2⟩
  obtain ⟨V, W, hV, _, hv, hw, hall⟩ := generalized_tube_lemma hk compact_unitSphere5
    (open_scalarFeasible h hr hg b (F p / 2)) hsub
  have he {x X} (hx : x ∈ V) (hX : X ∈ unitSphere5) : (x, X) ∈ scalarFeasible R m U γ b (F p / 2) :=
    hall ⟨hx, hw hX⟩
  obtain ⟨X, hX⟩ := hd
  refine ⟨γ, b, F p / 2, V, hg, hT, hb, half_pos hc, hV, hv, fun _ hx => (he hx hX).1.1,
    fun x hx => ⟨(he hx hX).2.2, fun l _ v hv' => ?_⟩⟩
  rw [scalar_regular_principal h (he hx hX).1.1 hr γ v b l hv']
  exact mul_le_mul_of_nonneg_left
    (all_scalarDirections (fun _ hY => (he hx hY).1.2) _)
    (by unfold Regular.sigma Regular.bump; positivity)

end ScalarRegularSelection

end TruthMines.Results.BlackRingRigidity.RingGauge
