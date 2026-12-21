module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.Duhamel
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SupportCalculus

import Mathlib.Algebra.Lie.OfAssociative

/-!
# Internal dynamics and the interaction boundary
-/

@[expose] public section

open Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

/-- Terms supported entirely inside a given region. -/
def Interaction.internal (Φ : Interaction d a b) (X : Finset ι) (t : ℝ) : SpinOp d :=
  ∑ Z ∈ X.powerset, Φ.term Z t

/-- Terms whose supports touch both a region and its complement. -/
noncomputable def surface (X : Finset ι) : Finset (Finset ι) := by
  classical
  exact (Finset.univ : Finset ι).powerset.filter fun Z => ¬ Z ⊆ X ∧ ¬ Disjoint Z X

theorem Interaction.mem_boundary_of_surface (Φ : Interaction d a b) {X Z : Finset ι}
    (hZ : Z ∈ surface X) {x : ι} (hX : x ∈ X) (hx : x ∈ Z) {r : ℝ}
    (hr : r ∈ Icc a b) (hn : Φ.term Z r ≠ 0) : x ∈ Φ.boundary X := by
  classical
  have hz := (Finset.mem_filter.mp hZ).2
  have h₁ : (Z ∩ X).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hx, hX⟩⟩
  have h₂ : (Z \ X).Nonempty := Finset.sdiff_nonempty.mpr hz.1
  apply Finset.mem_filter.mpr
  exact ⟨hX, Z, hx, h₁, h₂, r, hr, hn⟩

theorem Interaction.continuousOn_internal (Φ : Interaction d a b) (X : Finset ι) :
    ContinuousOn (Φ.internal X) (Icc a b) :=
  continuousOn_finsetSum _ fun Z _ => Φ.continuousOn_term Z

theorem Interaction.isHermitian_internal (Φ : Interaction d a b) (X : Finset ι)
    (t : ℝ) (ht : t ∈ Icc a b) : (Φ.internal X t).IsHermitian := by
  change star (Φ.internal X t) = Φ.internal X t
  unfold Interaction.internal
  rw [star_sum]
  exact Finset.sum_congr rfl fun Z _ => Φ.isHermitian_term Z t ht

private theorem supportedOn_sum {γ : Type*} (X : Finset ι) (s : Finset γ) (A : γ → SpinOp d)
    (hA : ∀ i ∈ s, SupportedOn X (A i)) : SupportedOn X (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (supportedOn_zero (d := d) X)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact supportedOn_add (hA i (Finset.mem_insert_self i s))
      (ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)))

theorem Interaction.supportedOn_internal (Φ : Interaction d a b) (X : Finset ι)
    (t : ℝ) (ht : t ∈ Icc a b) : SupportedOn X (Φ.internal X t) :=
  supportedOn_sum X X.powerset (fun Z => Φ.term Z t) fun Z hZ =>
    (Φ.supported_term Z t ht).mono (Finset.mem_powerset.mp hZ)

/-- Non-crossing external terms make no contribution to the commutator. -/
theorem Interaction.external_commutator (Φ : Interaction d a b) {X : Finset ι}
    {A : SpinOp d} (hA : SupportedOn X A) {t : ℝ} (ht : t ∈ Icc a b) :
    ⁅Φ.hamiltonian t - Φ.internal X t, A⁆ =
      ∑ Z ∈ surface X, ⁅Φ.term Z t, A⁆ := by
  classical
  let _ : LieRing (SpinOp d) := LieRing.ofAssociativeRing
  let S := (Finset.univ : Finset ι).powerset
  have hinside : X.powerset = S.filter (fun Z => Z ⊆ X) := by
    ext Z
    simp [S]
  have hext : Φ.hamiltonian t - Φ.internal X t = ∑ Z ∈ S.filter (fun Z => ¬ Z ⊆ X), Φ.term Z t := by
    change (∑ Z ∈ S, Φ.term Z t) - (∑ Z ∈ X.powerset, Φ.term Z t) = _
    rw [hinside, ← Finset.sum_filter_add_sum_filter_not S (fun Z => Z ⊆ X)]
    abel
  rw [hext, sum_lie]
  simp only [surface, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases hZX : Z ⊆ X
  · simp [hZX]
  · by_cases hdis : Disjoint Z X
    · have hcomm := (Φ.supported_term Z t ht).commute hA hdis
      simp [hZX, hdis, hcomm.lie_eq]
    · simp [hZX, hdis]

/-- Tensor extension as a continuous real-linear map on matrix operators. -/
noncomputable def spinLiftCLM (d : ι → ℕ) (X : Finset ι) :
    Kitaev.Op (WordOn d X) →L[ℝ] SpinOp d :=
  ({ toFun := spinLift X
     map_add' := spinLift_add X
     map_smul' := fun r A => spinLift_smul X (r : ℂ) A } :
      Kitaev.Op (WordOn d X) →ₗ[ℝ] SpinOp d).toContinuousLinearMap

/-- Extraction at a fixed spectator word as a continuous real-linear map. -/
noncomputable def spinExtractCLM (d : ι → ℕ) (X : Finset ι) (z : WordOff d X) :
    SpinOp d →L[ℝ] Kitaev.Op (WordOn d X) :=
  ({ toFun := spinExtract X z
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
      SpinOp d →ₗ[ℝ] Kitaev.Op (WordOn d X)).toContinuousLinearMap

/-- The internal propagator can be constructed on the actual internal tensor
factors. Its lift acts trivially outside X. -/
theorem Interaction.exists_internal_propagator (Φ : Interaction d a b) (hab : a ≤ b)
    (hd : ∀ i, 0 < d i) (X : Finset ι) :
    ∃ U : ℝ → ℝ → SpinOp d,
      IsMatrixPropagator (Φ.internal X) a b U ∧
        (∀ s, Continuous (fun t => U t s)) ∧ ∀ t s, SupportedOn X (U t s) := by
  classical
  let z : WordOff d X := fun i => ⟨0, hd i.1⟩
  let H : ℝ → SpinOp (fun i : {i // i ∈ X} => d i.1) :=
    fun t => spinExtract X z (Φ.internal X t)
  have hHc : ContinuousOn H (Icc a b) :=
    (spinExtractCLM d X z).continuous.comp_continuousOn (Φ.continuousOn_internal X)
  have hHerm (r : ℝ) (hr : r ∈ Icc a b) : (H r).IsHermitian := by
    change (spinExtract X z (Φ.internal X r))ᴴ = spinExtract X z (Φ.internal X r)
    rw [← spinExtract_adjoint, (Φ.isHermitian_internal X r hr).eq]
  obtain ⟨V, hV, hVc⟩ := exists_matrixPropagator hab H hHc hHerm
  let U := fun t s : ℝ => spinLift X (V t s)
  refine ⟨U, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    change spinLift X (V t t) = 1
    rw [hV.identity t ht, spinLift_one]
  · intro t ht s hs
    exact Kitaev.inflate_unitary (splitSpinSites d X) (hV.unitary t ht s hs)
  · intro s hs t ht
    let T := spinLiftCLM d X
    have hv := T.hasFDerivAt.comp_hasDerivWithinAt t (hV.hasDerivWithinAt s hs t ht)
    have heq : T ((-Complex.I) • (H t * V t s)) =
        (-Complex.I) • (Φ.internal X t * U t s) := by
      change spinLift X ((-Complex.I) • (spinExtract X z (Φ.internal X t) * V t s)) = _
      rw [spinLift_smul, spinLift_mul, (Φ.supportedOn_internal X t ht).spinLift_extract z]
    rw [heq] at hv
    exact hv
  · intro t ht r hr s hs
    change spinLift X (V t r) * spinLift X (V r s) = spinLift X (V t s)
    rw [← spinLift_mul, hV.comp t ht r hr s hs]
  · intro s
    exact (spinLiftCLM d X).continuous.comp (hVc s)
  · intro t s
    exact ⟨V t s, rfl⟩

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
