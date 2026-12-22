module

public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWavePhysicalCauchy
public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWavePhysicalWeak

/-!
# The physical shifted-wave Cauchy theorem on native Bessel data

A genuinely spatial, bounded measurable shift couples the physical velocity
to the weak gradient. The bounded trajectory map acts on all H¹ × L² data and
L² forcing. It classifies all original spacetime weak solutions, identifies the
two endpoint velocities, and obeys the signed, non-augmented physical energy law.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory TemperedDistribution InnerProductSpace
open scoped SchwartzMap BesselPotentialSpace
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed
attribute [local instance] Variational.weakDualNorm Variational.weakDualSpace
  Variational.waveFormNorm Variational.waveFormSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem deriv_bilinOperator {a : ℝ → Form V} (ca : ContDiff ℝ 1 a) (r : ℝ) :
    deriv (fun q => continuousLinearMapOfBilin (𝕜 := ℝ) (a q)) r=continuousLinearMapOfBilin (𝕜 := ℝ) (deriv a r) := by
  let R := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T := (ContinuousLinearMap.compL ℝ V (V→L[ℝ]ℝ) V) R
  change deriv (fun q => T (a q)) r=T (deriv a r)
  exact (T.hasFDerivAt.comp_hasDerivAt r ((contDiff_one_iff_deriv.mp ca).1 r).hasDerivAt).deriv

theorem realized_coefficients {J : V →L[ℝ] H} {s t : ℝ} (G : PrincipalForms J s t) :
    (∀ r∈Icc s t,∀ u v,inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (G.stiffness r) u) v=inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (G.stiffness r) v) u) ∧
    (∀ r∈Icc s t,∀ w v,inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (G.mass r) w) v=inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (G.mass r) v) w) ∧
    (∃ k : ℝ,0<k ∧ ∀ r∈Icc s t,∀ v,k*‖v‖^2 ≤ inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (G.stiffness r) v) v+‖J v‖^2) ∧
    (∃ m : ℝ,0<m ∧ ∀ r∈Icc s t,∀ w,m*‖w‖^2 ≤ inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (G.mass r) w) w) := by
  simp only [continuousLinearMapOfBilin_apply]
  exact ⟨G.stiffness_symmetric,G.mass_symmetric,G.elliptic,G.mass_coercive⟩

private theorem principal_graph {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {J : V →L[ℝ] H} (L : D ≃L[ℝ] V) (inj : Function.Injective J) (den : DenseRange J)
    {s t : ℝ} (st : s<t) (G : PrincipalForms J s t) (C : ℝ → V →L[ℝ] H) (cC : ContDiff ℝ 1 C) :
    GraphSolutionSpec L J (fun r => continuousLinearMapOfBilin (𝕜 := ℝ) (G.stiffness r)) (fun r => continuousLinearMapOfBilin (𝕜 := ℝ) (G.mass r)) C st := by
  obtain ⟨sk,sm,ell,dens⟩ := realized_coefficients G
  exact on_energy_graph L J inj den _ _ C st (contDiff_bilinOperator G.stiffness_c1) (contDiff_bilinOperator G.mass_c1)
    cC sk sm ell dens

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed

open TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Mixed
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Rough
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Shifted
attribute [local instance] EuclideanWave.realBessel EuclideanWave.realBesselTower
attribute [local instance] Variational.weakDualNorm Variational.weakDualSpace
  Variational.waveFormNorm Variational.waveFormSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]


/-- Spatial shift data specified only on the physical slab need no exterior
smooth extension assumption. Combine with Rough.Medium.exists_of_contDiffOn
to start all three coefficient families on that slab. -/
theorem Medium.exists_over_base {n : ℕ} {s t : ℝ} (st : s<t) (base : Rough.Medium E n s t)
    (σ : ℝ → Fin n → Coefficient E) (cσ : ∀ i,ContDiffOn ℝ 1 (fun r => σ r i) (Icc s t)) :
    ∃ M : Medium E n s t, M.toMedium=base ∧ EqOn M.sigma σ (Icc s t) ∧
      ∀ i, EqOn (deriv (fun r => M.sigma r i)) (derivWithin (fun r => σ r i) (Icc s t)) (Icc s t) := by
  choose a ca ea da using fun i => Rough.exists_c1_extension_Icc st (cσ i)
  let M : Medium E n s t := { toMedium := base, sigma := fun r i => a i r, tSigma := ca }
  exact ⟨M,rfl,fun r hr => funext fun i => ea i hr,da⟩


/-- Nonvacuity on the actual Euclidean pivot: unit inertia and the identity
stiffness admit *any* prescribed bounded spatial shift that is C¹ on the
physical slab, including spatially nonconstant shifts of arbitrary size. -/
theorem Medium.unit_blocks_realize_shift {n : ℕ} {s t : ℝ} (st : s<t)
    (σ : ℝ → Fin n → Coefficient E) (cσ : ∀ i,ContDiffOn ℝ 1 (fun r => σ r i) (Icc s t)) :
    ∃ M : Medium E n s t,
      (∀ r,∀ᵐ x,M.rho r x=1 ∧ ∀ i j,M.A r i j x=if i=j then 1 else 0) ∧
      EqOn M.sigma σ (Icc s t) ∧
      ∀ i,EqOn (deriv (fun r => M.sigma r i)) (derivWithin (fun r => σ r i) (Icc s t)) (Icc s t) := by
  classical
  let coeff (k : ℝ) : Coefficient E := (memLp_top_const (μ:=(volume:Measure E)) k).toLp (fun _ => k)
  have val (k : ℝ) : ∀ᵐ x ∂(volume:Measure E), coeff k x=k := MemLp.coeFn_toLp _
  let A (i j : Fin n) := coeff (if i=j then 1 else 0)
  have mat : ∀ᵐ x ∂(volume:Measure E),∀ i j,A i j x=if i=j then 1 else 0 :=
    (ae_all_iff).mpr fun i => (ae_all_iff).mpr fun j => val _
  let base : Rough.Medium E n s t := {
    rho := fun _ => coeff 1
    A := fun _ => A
    trho := contDiff_const
    tA := fun _ _ => contDiff_const
    sym := fun _ _ => mat.mono fun x h i j => by rw [h i j,h j i]; by_cases e:i=j <;> simp_all [eq_comm]
    massLower := ⟨1,one_pos,fun _ _ => (val 1).mono fun _ h => h.ge⟩
    elliptic := ⟨1,one_pos,fun _ _ => mat.mono fun x h z => by
      simp only [h,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,pow_two,le_refl]⟩ }
  obtain ⟨M,hB,hs,hd⟩ := Medium.exists_over_base st base σ cσ
  refine ⟨M,fun r => ?_,hs,hd⟩
  rw [hB]
  exact (val 1).and mat

set_option maxHeartbeats 600000 in
/-- All initial data, all Bochner time-L² forces and all original mixed weak
solutions. No regularity in space or smallness of the shift coefficient is required. -/
theorem shiftedEuclideanWaveCauchy_holds : shiftedEuclideanWaveCauchy E := by
  intro n s t b st M
  let e := fun i : Fin n => b i
  let L := besselEnergyGraph b
  let G := M.toMedium.forms e
  let K := fun r => continuousLinearMapOfBilin (𝕜 := ℝ) (G.stiffness r)
  let N := fun r => continuousLinearMapOfBilin (𝕜 := ℝ) (G.mass r)
  let C := fun r => cross e (M.sigma r)
  have result := @principal_graph (energyDomain e) (Pivot E)
    (inferInstanceAs (NormedAddCommGroup (energyDomain e))) (inferInstanceAs (InnerProductSpace ℝ (energyDomain e)))
    (inferInstanceAs (CompleteSpace (energyDomain e))) (inferInstanceAs (NormedAddCommGroup (Pivot E)))
    (inferInstanceAs (InnerProductSpace ℝ (Pivot E))) (inferInstanceAs (CompleteSpace (Pivot E)))
    (BesselPotentialSpace E ℂ 1 2) (inferInstanceAs (NormedAddCommGroup (BesselPotentialSpace E ℂ 1 2)))
    (inferInstanceAs (NormedSpace ℝ (BesselPotentialSpace E ℂ 1 2))) (value e) L
    (value_injective e) (value_dense e) s t st G C (cross_c1 M e)
  obtain ⟨S,h⟩ := result
  have nval (r : ℝ) : N r=scale (M.rho r) := by
    apply ContinuousLinearMap.ext
    intro w
    exact (unique_continuousLinearMapOfBilin (𝕜 := ℝ) (G.mass r) (v := w) (fun _ => rfl)).symm
  have valK (r : ℝ) : deriv K r=continuousLinearMapOfBilin (𝕜 := ℝ) (deriv G.stiffness r) := deriv_bilinOperator G.stiffness_c1 r
  have valN (r : ℝ) : deriv N r=continuousLinearMapOfBilin (𝕜 := ℝ) (deriv G.mass r) := deriv_bilinOperator G.mass_c1 r
  have valC (r : ℝ) : deriv C r=cross e (fun i => deriv (fun y => M.sigma y i) r) := cross_derivative M e r
  have eEq (r : ℝ) (u : energyDomain e) (w : Pivot E) :
      mixedEnergy (K r) (N r) (joined u w)=physicalEnergy M.toMedium e r u w := by
    change (inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (G.mass r) w) w+inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (G.stiffness r) u) u)/2=_
    rw [continuousLinearMapOfBilin_apply (G.mass r) w w,
      continuousLinearMapOfBilin_apply (G.stiffness r) u u]
    exact congrArg₂ (fun m k : ℝ => (m+k)/2) (mass_pair M.toMedium e r w) (stiffness_pair M.toMedium e r u)
  have wEq (r : ℝ) (u : energyDomain e) (w g : Pivot E) :
      mixedPower (deriv K r) (deriv N r) (deriv C r) (joined u w) g=workRate M e r u w g := by
    rw [valK,valN,valC]
    change inner ℝ g w+(inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (deriv G.stiffness r) u) u-
      inner ℝ (continuousLinearMapOfBilin (𝕜 := ℝ) (deriv G.mass r) w) w)/2-
        inner ℝ (cross e (fun i => deriv (fun y => M.sigma y i) r) u) w=_
    rw [continuousLinearMapOfBilin_apply (deriv G.mass r) w w,continuousLinearMapOfBilin_apply (deriv G.stiffness r) u u]
    rw [cross_pairing e (fun i => deriv (fun y => M.sigma y i) r) u w]
    change inner ℝ g w+((deriv (M.toMedium.forms e).stiffness r) u u-
      (deriv (M.toMedium.forms e).mass r) w w)/2-_ = _
    rw [massRate_pair M.toMedium e r w,stiffnessRate_pair M.toMedium e r u]
    rfl
  refine ⟨S,?_⟩
  intro u₀ w₀ f
  obtain ⟨us,ws,cls,vel,work⟩ := h u₀ w₀ f
  refine ⟨us,ws,?_,vel,?_⟩
  · intro u w
    refine (weak_iff_physical_primitives M e st.le (L u₀) w₀ f u w).trans ?_
    simpa only [K,N,C,G,nval] using cls u w
  · intro a ha z hz
    let U := IccExtend st.le (S (u₀,w₀,f)).1
    let W := IccExtend st.le (S (u₀,w₀,f)).2
    have id := work a ha z hz
    change mixedEnergy (K z) (N z) (joined (L (U z)) (W z))-
        mixedEnergy (K a) (N a) (joined (L (U a)) (W a)) =
      ∫ r in a..z,mixedPower (deriv K r) (deriv N r) (deriv C r) (joined (L (U r)) (W r)) (f r) at id
    simp_rw [eEq,wEq] at id
    exact id

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Shifted
