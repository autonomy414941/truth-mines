module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# The von Neumann bicommutant theorem

For a unital star-subalgebra `A` of the bounded operators on a complex Hilbert space, the closures
of `A` in the strong and in the weak operator topology are both equal to the algebraic
bicommutant `A''`. Consequently Mathlib's `VonNeumannAlgebra` (defined by `A'' = A`) is the same
thing as a strongly closed, or a weakly closed, unital star-subalgebra.

The strong operator topology is Mathlib's topology of pointwise convergence `H →Lₚₜ[ℂ] H`, and the
weak operator topology is `H →WOT[ℂ] H`.

## References

* J. von Neumann, *Zur Algebra der Funktionaloperationen und Theorie der normalen Operatoren*,
  Math. Ann. 102 (1930).
* J. Dixmier, *Von Neumann Algebras*, Part I, Chapter 3.
* M. Takesaki, *Theory of Operator Algebras I*, Theorem II.3.9.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### One vector -/

/-- An operator in the bicommutant of `B` maps each vector into the closed cyclic subspace that
the vector generates under `B`. -/
theorem apply_mem_closure_of_mem_bicommutant (B : StarSubalgebra ℂ (H →L[ℂ] H))
    {S : H →L[ℂ] H} (hS : S ∈ centralizer (centralizer (B : Set (H →L[ℂ] H)))) (x : H) :
    S x ∈ closure ((fun b : H →L[ℂ] H => b x) '' (B : Set (H →L[ℂ] H))) := by
  let orbit : Submodule ℂ H :=
    (Subalgebra.toSubmodule B.toSubalgebra).map (ContinuousLinearMap.apply ℂ H x).toLinearMap
  let M : Submodule ℂ H := orbit.topologicalClosure
  have hM : (M : Set H) = closure ((fun b : H →L[ℂ] H => b x) '' (B : Set (H →L[ℂ] H))) := rfl
  have : CompleteSpace M := orbit.isClosed_topologicalClosure.completeSpace_coe
  have hstable (b : H →L[ℂ] H) (hb : b ∈ B) (y : H) (hy : y ∈ M) : b y ∈ M := by
    refine map_mem_closure b.continuous hy ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨b * a, show b * a ∈ B from mul_mem hb ha, rfl⟩
  have hP : M.starProjection ∈ centralizer (B : Set (H →L[ℂ] H)) := by
    intro b hb
    ext y
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (hstable b hb _ (M.starProjection_apply_mem y)) ?_ |>.symm
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hz' : ⟪(star b) z, y - M.starProjection y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (M.sub_starProjection_mem_orthogonal y) _
        (hstable _ (star_mem hb) z hz)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      map_sub] at hz'
    exact hz'
  have hx : x ∈ M := subset_closure ⟨1, one_mem B, rfl⟩
  have hcomm : M.starProjection (S x) = S x := by
    have h := congrArg (fun T : H →L[ℂ] H => T x) (hS _ hP)
    simpa [M.starProjection_eq_self_iff.mpr hx] using h
  rw [← hM]
  exact M.starProjection_eq_self_iff.mp hcomm

/-! ### Diagonal amplification -/

section Amplification

variable (H) (ι : Type*) [Fintype ι]

/-- The diagonal amplification `T ⊕ ⋯ ⊕ T` on the Hilbert direct sum of copies of `H`, as a
unital star-homomorphism. -/
def amplify : (H →L[ℂ] H) →⋆ₐ[ℂ] (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) where
  toFun T := ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun i => T.comp (ContinuousLinearMap.proj i)).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).toContinuousLinearMap)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => ContinuousLinearMap.adjoint_inner_left T (y i) (x i)

@[simp]
theorem amplify_apply (T : H →L[ℂ] H) (y : PiLp 2 (fun _ : ι => H)) (i : ι) :
    amplify H ι T y i = T (y i) := rfl

variable {H} {ι}

/-- The `(i, j)` operator entry of a bounded operator on `PiLp 2 (fun _ : ι => H)`. -/
def entry [DecidableEq ι]
    (R : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) (i j : ι) : H →L[ℂ] H :=
  ((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).toContinuousLinearMap).comp
      (R.comp (((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.single ℂ (fun _ : ι => H) j)))

omit [CompleteSpace H] [Fintype ι] in
theorem entry_apply [DecidableEq ι]
    (R : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) (i j : ι) (v : H) :
    entry R i j v = R (WithLp.toLp 2 (Pi.single j v)) i := rfl

omit [CompleteSpace H] in
theorem apply_eq_sum_entry [DecidableEq ι]
    (R : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) (y : PiLp 2 (fun _ : ι => H))
    (i : ι) : R y i = ∑ j, entry R i j (y j) := by
  have hy : y = ∑ j, WithLp.toLp 2 (Pi.single j (y j)) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy, map_sum]
  simp [entry_apply]

/-- Amplification carries the bicommutant of `A` into the bicommutant of the amplified algebra. -/
theorem amplify_mem_bicommutant (A : StarSubalgebra ℂ (H →L[ℂ] H)) {T : H →L[ℂ] H}
    (hT : T ∈ centralizer (centralizer (A : Set (H →L[ℂ] H)))) :
    amplify H ι T ∈ centralizer (centralizer
      (A.map (amplify H ι) : Set (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)))) := by
  classical
  intro R hR
  have hentry (i j : ι) : entry R i j ∈ centralizer (A : Set (H →L[ℂ] H)) := by
    intro a ha
    ext v
    have h := congrArg (fun S : PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) =>
      S (WithLp.toLp 2 (Pi.single j v)) i) (hR (amplify H ι a) ⟨a, ha, rfl⟩)
    have hsingle : amplify H ι a (WithLp.toLp 2 (Pi.single j v)) =
        WithLp.toLp 2 (Pi.single j (a v)) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    change a (R (WithLp.toLp 2 (Pi.single j v)) i) = R (WithLp.toLp 2 (Pi.single j (a v))) i
    rw [← hsingle]
    exact h
  ext y i
  have hcomm (j : ι) (v : H) : entry R i j (T v) = T (entry R i j v) :=
    congrArg (fun S : H →L[ℂ] H => S v) (hT _ (hentry i j))
  simp [apply_eq_sum_entry R, hcomm]

end Amplification

/-! ### Density and the bicommutant theorem -/

/-- **Von Neumann density theorem.** An operator in the bicommutant of a unital star-subalgebra is
approximated by the algebra simultaneously on any finite family of vectors. -/
theorem exists_mem_forall_norm_sub_lt (A : StarSubalgebra ℂ (H →L[ℂ] H)) {T : H →L[ℂ] H}
    (hT : T ∈ centralizer (centralizer (A : Set (H →L[ℂ] H)))) {ι : Type*} [Fintype ι]
    (x : ι → H) {ε : ℝ} (hε : 0 < ε) : ∃ a ∈ A, ∀ i, ‖a (x i) - T (x i)‖ < ε := by
  obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
    (apply_mem_closure_of_mem_bicommutant (A.map (amplify H ι)) (amplify_mem_bicommutant A hT)
      (WithLp.toLp 2 x)) ε hε
  refine ⟨a, ha, fun i => ?_⟩
  rw [dist_comm, dist_eq_norm] at hdist
  exact (PiLp.norm_apply_le (amplify H ι a (WithLp.toLp 2 x) - amplify H ι T (WithLp.toLp 2 x))
    i).trans_lt hdist

/-- The bounded operators with the strong operator topology, viewed inside the weak one. -/
private def strongToWeak (T : H →Lₚₜ[ℂ] H) : H →WOT[ℂ] H :=
  ContinuousLinearMapWOT.ofCLM (T : H →L[ℂ] H)

private theorem continuous_strongToWeak : Continuous (strongToWeak (H := H)) :=
  ContinuousLinearMapWOT.continuous_iff.mpr fun x _ =>
    continuous_const.inner (ContinuousEvalConst.continuous_eval_const (F := H →Lₚₜ[ℂ] H) x)

/-- Every commutant is closed in the weak operator topology. -/
theorem isClosed_wot_centralizer (S : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' centralizer S : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' centralizer S : Set (H →WOT[ℂ] H)) =
      ⋂ b ∈ S, ⋂ x : H, ⋂ y : H,
        {T : H →WOT[ℂ] H | ⟪star b y, T x⟫_ℂ = ⟪y, T (b x)⟫_ℂ} := by
    ext T
    simp only [mem_image, mem_iInter, mem_ofPred_eq, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    constructor
    · rintro ⟨T, hT, rfl⟩ b hb x y
      exact congrArg (fun R : H →L[ℂ] H => ⟪y, R x⟫_ℂ) (hT b hb)
    · intro h
      refine ⟨T.toCLM, fun b hb => ?_, rfl⟩
      ext x
      exact ext_inner_left ℂ fun y => h b hb x y
  rw [heq]
  refine isClosed_biInter fun b _ => isClosed_iInter fun x => isClosed_iInter fun y => ?_
  exact isClosed_eq (ContinuousLinearMapWOT.continuous_inner_apply continuous_id x (star b y))
    (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (b x) y)

/-- **Von Neumann bicommutant theorem, strong operator topology.** The strong closure of a unital
star-subalgebra of `B(H)` is its bicommutant. -/
theorem closure_strong_eq_bicommutant (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        (A : Set (H →L[ℂ] H))) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        centralizer (centralizer (A : Set (H →L[ℂ] H))) := by
  apply Subset.antisymm
  · have hclosed : IsClosed (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        centralizer (centralizer (A : Set (H →L[ℂ] H)))) := by
      convert (isClosed_wot_centralizer (centralizer (A : Set (H →L[ℂ] H)))).preimage
        continuous_strongToWeak using 1
      ext T
      constructor
      · rintro ⟨T, hT, rfl⟩
        exact ⟨T, hT, rfl⟩
      · rintro ⟨S, hS, hST⟩
        exact ⟨S, hS, congrArg ContinuousLinearMapWOT.toCLM hST⟩
    exact closure_minimal (image_mono subset_centralizer_centralizer) hclosed
  · rintro _ ⟨T, hT, rfl⟩
    rw [mem_closure_iff_nhds_basis
      ((PointwiseConvergenceCLM.hasBasis_nhds_zero_of_basis (σ := RingHom.id ℂ) (E := H)
        (Metric.nhds_basis_ball (x := (0 : H)))).nhds_of_zero _)]
    rintro ⟨s, ε⟩ ⟨hs, hε⟩
    have : Finite s := hs
    have := Fintype.ofFinite s
    obtain ⟨a, ha, haT⟩ := exists_mem_forall_norm_sub_lt A hT (fun x : s => (x : H)) hε
    exact ⟨_, ⟨a, ha, rfl⟩, fun x hx => mem_ball_zero_iff.mpr (haT ⟨x, hx⟩)⟩

/-- **Von Neumann bicommutant theorem, weak operator topology.** The weak closure of a unital
star-subalgebra of `B(H)` is its bicommutant. -/
theorem closure_weak_eq_bicommutant (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMapWOT.ofCLM '' (A : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) =
      ContinuousLinearMapWOT.ofCLM '' centralizer (centralizer (A : Set (H →L[ℂ] H))) := by
  refine Subset.antisymm (closure_minimal (image_mono subset_centralizer_centralizer)
    (isClosed_wot_centralizer _)) ?_
  rintro _ ⟨T, hT, rfl⟩
  have hmem : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H T ∈
      closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        (A : Set (H →L[ℂ] H))) :=
    (closure_strong_eq_bicommutant A).symm ▸ ⟨T, hT, rfl⟩
  exact map_mem_closure (f := strongToWeak (H := H)) continuous_strongToWeak hmem
    (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)

/-- For a unital star-subalgebra of `B(H)`, being its own bicommutant, being strongly closed and
being weakly closed are equivalent. -/
theorem bicommutant_eq_self_tfae (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    List.TFAE [centralizer (centralizer (A : Set (H →L[ℂ] H))) = A,
      IsClosed (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        (A : Set (H →L[ℂ] H))),
      IsClosed (ContinuousLinearMapWOT.ofCLM '' (A : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H))] := by
  tfae_have 1 → 2 := fun h => by
    have h' := closure_strong_eq_bicommutant A
    rw [h] at h'
    exact closure_eq_iff_isClosed.mp h'
  tfae_have 2 → 1 := fun h => by
    have h' := closure_strong_eq_bicommutant A
    rw [h.closure_eq] at h'
    exact (image_injective.mpr (fun _ _ hST => hST) h').symm
  tfae_have 1 → 3 := fun h => by
    have h' := closure_weak_eq_bicommutant A
    rw [h] at h'
    exact closure_eq_iff_isClosed.mp h'
  tfae_have 3 → 1 := fun h => by
    have h' := closure_weak_eq_bicommutant A
    rw [h.closure_eq] at h'
    exact (image_injective.mpr ContinuousLinearMapWOT.ofCLM_injective h').symm
  tfae_finish

/-- A weakly closed unital star-subalgebra of `B(H)`, as a Mathlib von Neumann algebra. -/
def vonNeumannOfIsClosed (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (hA : IsClosed (ContinuousLinearMapWOT.ofCLM '' (A : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H))) :
    VonNeumannAlgebra H where
  toStarSubalgebra := A
  centralizer_centralizer' := ((bicommutant_eq_self_tfae A).out 1 3).mpr hA

/-- Every Mathlib von Neumann algebra is closed in the weak operator topology. -/
theorem isClosed_weak_vonNeumannAlgebra (M : VonNeumannAlgebra H) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' (M : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) :=
  ((bicommutant_eq_self_tfae M.toStarSubalgebra).out 1 3).mp M.centralizer_centralizer

end TruthMines.Core.OperatorTheory.OperatorAlgebras
