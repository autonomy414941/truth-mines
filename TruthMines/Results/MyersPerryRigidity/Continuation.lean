module
public import TruthMines.Results.MyersPerryRigidity.ScalarOperators

/-! The two Goal definitions are open proof targets. Neither is a field of
StationaryVacuum or a hypothesis of the public claim. -/
@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

def radius (x : Vec5) : ℝ := r (coords x)
def band (l u : ℝ) : Set Vec5 := {x | l < radius x ∧ radius x < u}
def stationaryOn (Z : VecField5) (S : Set Vec5) : Prop :=
  ∀ x ∈ S, ∀ t : ℝ, Z (x + t • basisVec5 0) = Z x

def normal (m : Sym2Field5) (x : Vec5) : Vec5 :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm fun i =>
    ∑ j, (m x)⁻¹ i j * pderiv5 j radius x

/-- Only the field is extended smoothly to the other side. Killing is
required solely on the exterior. Positive radial derivative of F fixes
the nondegenerate side. -/
def ExteriorGermGoal : Prop :=
  ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
    let m := g ∘ coords
    let L := normal m
    let F := fun x => quadForm5 (m x) (L x)
    (∀ x, radius x = 1 → 0 < L x 0 ∧
      0 < ∑ i : Fin 4, x i.succ * pderiv5 i.succ F x) →
    ∃ δ : ℝ, 0 < δ ∧ band (1-δ) (1+δ) ⊆ coords ⁻¹' U ∧
      ∃ V : VecField5, ContDiffOn ℝ ∞ V (band (1-δ) (1+δ)) ∧
        stationaryOn V (band (1-δ) (1+δ)) ∧
        IsKillingField5 V m (band 1 (1+δ)) ∧
        ∀ x, radius x = 1 → (∃ h : ℝ, 0 < h ∧ V x = h • L x) ∧
          covDerivVec5 m V V x = V x

def strictLevel (m : Sym2Field5) (x : Vec5) : Prop :=
  0 < quadForm5 (m x) (normal m x) ∧
  ∀ v : Vec5, v ≠ 0 → quadForm5 (m x) v = 0 →
    bilinForm5 (m x) v (basisVec5 0) = 0 → fderiv ℝ radius x v = 0 →
    (∑ i : I, ∑ j : I, v i * v j * (pderiv5 i (pderiv5 j radius) x -
      ∑ k : I, christoffel5 m x k i j * pderiv5 k radius x)) < 0

/-- Stationary regular-level continuation on a full shell, with no
requirement that the given field preserve the radial coordinate. -/
def ShellGoal : Prop :=
  ∀ (g : MetricField) (U : Set E), StationaryVacuum g U →
    ∀ l R : ℝ, 1 < l → l < R →
    (∀ x, radius x = R → strictLevel (g ∘ coords) x) →
    ∀ Z : VecField5, ContDiffOn ℝ ∞ Z (band l R) → stationaryOn Z (band l R) →
    IsKillingField5 Z (g ∘ coords) (band l R) →
    ∃ S : ℝ, R < S ∧ ∃ Y : VecField5, ContDiffOn ℝ ∞ Y (band l S) ∧
      stationaryOn Y (band l S) ∧ IsKillingField5 Y (g ∘ coords) (band l S) ∧
      EqOn Y Z (band l R)

/-- The gauge used on either side of a regular level and on the
one-sided null collar. The auxiliary form is solved by transport. -/
structure Gauge (m : Sym2Field5) (S : Set Vec5) (Z L : VecField5) (A : Sym2Field5) : Prop where
  openSet : IsOpen S
  field : ContDiffOn ℝ ∞ Z S
  geodesics : ContDiffOn ℝ ∞ L S
  auxiliary : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) S
  skew : ∀ x ∈ S, ∀ i j, A x i j + A x j i = 0
  affine : ∀ x ∈ S, covDerivVec5 m L L x = 0
  transverse : ∀ x ∈ S, ∀ j, ∑ i, L x i * lieDerivMetric5 Z m x i j = 0
  ode : ∀ x ∈ S, ∀ i j,
    ∑ k, L x k * covDerivSym2_5 m A x k i j =
      (∑ k, covDerivVec10_5 m L x j k * lieDerivMetric5 Z m x i k) -
      (∑ k, covDerivVec10_5 m L x i k * lieDerivMetric5 Z m x j k)

variable {g : MetricField} {U : Set E} {S : Set Vec5} {Z L : VecField5} {A : Sym2Field5}

theorem Gauge.transverseIdentities (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) (x : Vec5) (hx : x ∈ S) (i j : I) :
    let m := g ∘ coords
    (∑ k, L x k * ikCurlP5 m Z A x i j k) = 0 ∧
    ikDeformBdot5 m Z L A x i j = transverseChristoffelDef5 Z L m x i j := by
  have v := h.toIK
  have t := ionescu_klainerman_transport_equations d.openSet
    (fun i j => (v.smooth i j).mono hs) d.field d.geodesics d.auxiliary
    (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne)
    d.affine d.transverse d.ode
  exact ⟨t.1 x hx i j, t.2.1 x hx i j⟩

theorem Gauge.killing_of_B_zero (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) {V : Set Vec5} (hv : V ⊆ S)
    (hb : ∀ x ∈ V, ∀ i j, ikDeformB5 (g ∘ coords) Z A x i j = 0) :
    IsKillingField5 Z (g ∘ coords) V := by
  intro x hx i j
  have v := h.toIK
  have t := lieDerivMetric5_eq_symm_ikDeformB5 (Z := Z) (A_aux := A) d.openSet
    (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne) (hv hx) (d.skew x (hv hx))
  rw [t.1 i j]
  simp [hb x hx]


variable {K : Set Vec5} {w : Vec5 → ℝ}

/-- The merged curvature-wave equation applied to the actual stationary
vacuum pullback. The right side needs no second derivative of a defect. -/
theorem Gauge.modifiedWave (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) (hk : IsCompact K) (hi : K ⊆ S)
    (c : Coefficients S (g ∘ coords) L) (j : Jets K w (g ∘ coords) Z L A)
    (p q r t : I) :
    let m := g ∘ coords
    let W := ikModifiedCurvature5 m Z A
    Controlled K w (fun x => ∑ a : I, ∑ b : I, (m x)⁻¹ b a *
      covDeriv14_5 m (covDeriv13_5 m W) x b a p q r t) := by
  intro m W
  let B := ikDeformB5 m Z A
  let P := ikCurlP5 m Z A
  have hΓ (i a l : I) : Controlled K w (fun x =>
      covDeriv11_5 m B x a i l + (1/2 : ℝ) * P x i l a) :=
    (j.dB a i l).add ((j.P i l a).smul _)
  refine Controlled.rewrite (fun x hx =>
    ionescu_klainerman_modified_curvature_wave_equation h.toIK d.openSet hs
      d.field d.auxiliary d.skew (hi hx) p q r t) ?_
  apply Controlled.add
  · refine Controlled.sum fun a => Controlled.sum fun b => ?_
    exact Controlled.mul_right hk hi
      ((Controlled.sum fun l => Controlled.mul_right hk hi (j.B b l) (c.inv l a)).add
       (Controlled.sum fun l => Controlled.mul_left hk hi (c.inv b l) (j.B a l)))
      ((c.ddR b a p q r t).add (c.Q b a p q r t))
  · refine Controlled.sum fun a => Controlled.sum fun b =>
      Controlled.mul_left hk hi (c.inv b a) ?_
    have pp := control_penrose hk hi (j.effective hk hi c) c.R b a p q r t
    have a₁ := control_action hk hi
      (D := fun x i l => covDeriv11_5 m B x b i l)
      (T := fun x i l n o => covDeriv13_5 m (riemann5 m) x a i l n o)
      (j.dB b) (c.dR a) p q r t
    have a₂ := control_action hk hi
      (T := fun x i l n o => covDeriv14_5 m (covDeriv13_5 m (riemann5 m)) x b a i l n o)
      j.B (c.ddR b a) p q r t
    have a₃ := control_connection_action hk hi
      (D := fun x i e l => covDeriv11_5 m B x e i l + (1/2 : ℝ) * P x i l e)
      hΓ c.dR b a p q r t
    have a₄ := control_action hk hi
      (D := fun x i l => (1/2 : ℝ) * covDeriv12_5 m P x b i l a)
      (fun i l => (j.dP b i l a).smul _) c.R p q r t
    have a₅ := control_action hk hi
      (D := fun x i l => (1/2 : ℝ) * P x i l a)
      (T := fun x i l n o => covDeriv13_5 m (riemann5 m) x b i l n o)
      (fun i l => (j.P i l a).smul _) (c.dR b) p q r t
    exact (((((a₁.add a₂).sub a₃).sub a₄).sub a₅).sub pp.1).sub pp.2

/-- All three differentiated transport equations. Only the wave derivative
enters as a new source. The equations hold on the gauge tube, not just at
a particular horizon or for a prescribed angular action. -/
theorem Gauge.firstDerivativeTransport (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) (hk : IsCompact K) (hi : K ⊆ S)
    (c : Coefficients S (g ∘ coords) L) (j : Jets K w (g ∘ coords) Z L A) :
    let m := g ∘ coords
    (∀ a p q, Controlled K w (fun x => ∑ i : I,
      L x i * covDeriv2_11_5 m (ikDeformB5 m Z A) x i a p q)) ∧
    (∀ a p q, Controlled K w (fun x => ∑ i : I,
      L x i * covDeriv2_11_5 m (ikDeformBdot5 m Z L A) x i a p q)) ∧
    (∀ a p q r, Controlled K w (fun x => ∑ i : I,
      L x i * covDeriv2_12_5 m (ikCurlP5 m Z A) x i a p q r)) := by
  intro m
  have v := h.toIK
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
    · exact Controlled.smul (1/2) (Controlled.sum fun i =>
        (Controlled.mul_left hk hi (c.ddL a r i) (j.P p q i)).add
        (Controlled.mul_left hk hi (c.dL r i) (j.dP a p q i)))
    · exact Controlled.smul (1/2) (Controlled.sum fun i =>
        Controlled.mul_left hk hi (c.dL a i) (j.dP i p q r))
    · exact Controlled.smul (1/2) (Controlled.sum fun i => Controlled.mul_left hk hi (c.dir i)
        (((Controlled.sum fun l => Controlled.mul_left hk hi (c.R p l i a) (j.P l q r)).sub
          (Controlled.sum fun l => Controlled.mul_left hk hi (c.R l q i a) (j.P p l r))).sub
          (Controlled.sum fun l => Controlled.mul_left hk hi (c.R l r i a) (j.P p q l))))

/-- Flatness on an arbitrary subset of the tube. This includes the
covariant derivative slots of the transport field. -/
theorem Gauge.flatFields (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) {H : Set Vec5} (hh : H ⊆ S)
    (hπ : ∀ i j, AmbientFlat5 S H (fun x => lieDerivMetric5 Z (g ∘ coords) x i j))
    (hA : ∀ i j, AmbientFlat5 S H (fun x => A x i j)) :
    (∀ i, AmbientFlat5 S H (waveField (g ∘ coords) Z A i)) ∧
    (∀ i, AmbientFlat5 S H (transportField (g ∘ coords) Z L A i)) := by
  have v := h.toIK
  have sm := fun i j => (v.smooth i j).mono hs
  have hd := fun x (hx : x ∈ S) => (v.lorentzian x (hs hx)).det_neg.ne
  have Γ := contDiffOn_christoffel5 d.openSet sm hd
  obtain ⟨hb, hbd, hp, hw⟩ := ik_tensors_flat5 d.openSet hh sm d.field d.geodesics
    (fun x hx => (v.lorentzian x (hs hx)).isSymm) hd hπ hA
  refine ⟨fun i => hw i.1 i.2.1 i.2.2.1 i.2.2.2, ?_⟩
  rintro ⟨_ | a, (⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j,k⟩))⟩
  · exact hb i j
  · exact hbd i j
  · exact hp i j k
  · exact flat_covDeriv11_5 d.openSet hh Γ hb a i j
  · exact flat_covDeriv11_5 d.openSet hh Γ hbd a i j
  · exact flat_covDeriv12_5 d.openSet hh Γ hp a i j k

theorem Gauge.smoothFields (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) :
    (∀ i, ContDiffOn ℝ ∞ (waveField (g ∘ coords) Z A i) S) ∧
    (∀ i, ContDiffOn ℝ ∞ (transportField (g ∘ coords) Z L A i) S) := by
  have v := h.toIK
  have sm := fun i j => (v.smooth i j).mono hs
  have dz := smoothComponent5 d.field
  have hπ (i j : I) : ContDiffOn ℝ ∞ (fun x => lieDerivMetric5 Z (g ∘ coords) x i j) S :=
    ((ContDiffOn.sum fun k _ => (dz k).mul
      (contDiffOn_pderiv5_of_isOpen d.openSet (sm i j) k)).add
      (ContDiffOn.sum fun k _ => (sm k j).mul
        (contDiffOn_pderiv5_of_isOpen d.openSet (dz k) i))).add
      (ContDiffOn.sum fun k _ => (sm i k).mul
        (contDiffOn_pderiv5_of_isOpen d.openSet (dz k) j))
  obtain ⟨hw,hb⟩ := d.flatFields h hs (empty_subset S)
    (fun i j => ⟨hπ i j, by simp⟩) (fun i j => ⟨d.auxiliary i j, by simp⟩)
  exact ⟨fun i => (hw i).1, fun i => (hb i).1⟩

theorem Gauge.ordinaryTransport (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) (hk : IsCompact K) (hi : K ⊆ S)
    (c : Coefficients S (g ∘ coords) L) (j : Jets K w (g ∘ coords) Z L A)
    (i : TransportSlot) :
    Controlled K w (along L (transportField (g ∘ coords) Z L A i)) := by
  have v := h.toIK
  have eqs := ionescu_klainerman_transport_equations d.openSet
    (fun i k => (v.smooth i k).mono hs) d.field d.geodesics d.auxiliary
    (fun y hy => (v.lorentzian y (hs hy)).isSymm)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne)
    d.affine d.transverse d.ode
  obtain ⟨hB,hBd,hP⟩ := d.firstDerivativeTransport h hs hk hi c j
  let m := g ∘ coords
  rcases i with ⟨_ | a, (⟨p,q⟩ | (⟨p,q⟩ | ⟨p,q,r⟩))⟩
  · exact along11 hk hi c j.B p q (j.Bd p q)
  · refine along11 hk hi c j.Bd p q ?_
    refine Controlled.rewrite (fun x hx =>
      eq_sub_of_add_eq ((eqs.2.2.1 x (hi hx) p q))) ?_
    exact (Controlled.sum fun i => Controlled.sum fun l => Controlled.mul_left hk hi
      ((c.dir i).mul (c.dir l)) (j.effective hk hi c p l i q)).sub
      ((Controlled.sum fun i => Controlled.mul_left hk hi (c.dL q i) (j.Bd p i)).smul 2)
  · refine along12 hk hi c j.P p q r (Controlled.half ?_)
    refine Controlled.rewrite (fun x hx => eq_sub_of_add_eq (eqs.2.2.2 x (hi hx) p q r)) ?_
    exact ((Controlled.sum fun i => Controlled.mul_left hk hi (c.dir i) (j.W p q i r)).add
      (Controlled.sum fun i => Controlled.sum fun l => Controlled.mul_left hk hi (c.dir i)
        ((Controlled.mul_right hk hi (j.B l i) (c.R p q l r)).add
         (Controlled.mul_right hk hi (j.B l r) (c.R p q i l))))).sub
      ((Controlled.sum fun i => Controlled.mul_left hk hi (c.dL r i) (j.P p q i)).smul (1/2))
  · exact along12 hk hi c
      (P := fun x u e l => covDeriv11_5 m (ikDeformB5 m Z A) x e u l)
      (fun u e l => j.dB e u l) p a q (hB a p q)
  · exact along12 hk hi c
      (P := fun x u e l => covDeriv11_5 m (ikDeformBdot5 m Z L A) x e u l)
      (fun u e l => j.dBd e u l) p a q (hBd a p q)
  · exact along13 hk hi c
      (T := fun x u e l n => covDeriv12_5 m (ikCurlP5 m Z A) x e u l n)
      (fun u e l n => j.dP e u l n) p a q r (hP a p q r)

/-- Closed scalar system for a precompact portion of the geodesic tube.
The same inequality covers a null or a spacelike transverse field. -/
theorem Gauge.compactEstimate (h : StationaryVacuum g U) (hs : S ⊆ coords ⁻¹' U)
    (d : Gauge (g ∘ coords) S Z L A) (hk : IsCompact K) (hi : K ⊆ S) :
    let m := g ∘ coords
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      (∑ j : WaveSlot, |scalarBox m (waveField m Z A j) x|) +
      (∑ i : TransportSlot, |along L (transportField m Z L A i) x|) ≤
      C * envelope m Z L A x := by
  intro m
  have v := h.toIK
  have c := coefficients d.openSet (fun i k => (v.smooth i k).mono hs)
    (fun y hy => (v.lorentzian y (hs hy)).det_neg.ne) d.geodesics
  have j := envelope_jets (Z := Z) (A := A) hk hi c
  have hw := (d.smoothFields h hs).1
  have wav (i : WaveSlot) :
      Controlled K (envelope m Z L A) (scalarBox m (waveField m Z A i)) := by
    rcases i with ⟨p,q,r,t⟩
    exact scalar_of_covariant_wave hk hi d.openSet c j
      (fun a b e f => hw (a,b,e,f)) p q r t (d.modifiedWave h hs hk hi c j p q r t)
  have tr := d.ordinaryTransport h hs hk hi c j
  obtain ⟨C,hC,hbound⟩ := (Controlled.sum_abs wav).add (Controlled.sum_abs tr)
  exact ⟨C,hC,fun x hx => (le_abs_self _).trans (hbound x hx)⟩

end TruthMines.Results.MyersPerryRigidity
