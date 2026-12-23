module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicRankFiber
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicRowCut

/-!
# Compact Whittaker test realization at every finite place and rank

The proof matches the test on a single genuine last-row fiber by rank
induction, propagates the match across a row chart using smoothness, and
uses the compact-subgroup character cuts to patch over the compact row
projection. This is the compact-test inclusion in the local Kirillov
model, not the injectivity theorem for restriction from an arbitrary GL
representation.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

private def MirabolicScaledTestRealization (n : ℕ) (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] : Prop :=
  ∀ (ρ : Representation ℂ (mirabolicSubgroup (n + 1) Fv) V), IsSmooth ρ →
    ∀ l : V →ₗ[ℂ] W, IsMirabolicWhittakerFunctional v ρ l →
      ∀ (w₀ : V) (f : Gn n Fv → ℂ), IsMirabolicCompactTest v f →
        ∃ w, mirabolicWhittakerEvaluation v ρ l w = fun A => f A • l w₀

private theorem exists_mirabolic_matching_fiber
    (ih : MirabolicScaledTestRealization v n V W)
    (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V)
    (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] W) (w₀ : V)
    (hl : IsMirabolicWhittakerFunctional v ρ l)
    (f : Gn (n + 1) Fv → ℂ) (hf : IsMirabolicCompactTest v f)
    (S : Gn (n + 1) Fv) :
    ∃ w : V, ∀ q : mirabolicSubgroup (n + 1) Fv,
      mirabolicWhittakerEvaluation v ρ l w (q.val * S) = f (q.val * S) • l w₀ := by
  let j : mirabolicSubgroup (n + 1) Fv →* mirabolicSubgroup (n + 2) Fv :=
    (mirabolicLevi (n + 1) Fv).comp (mirabolicSubgroup (n + 1) Fv).subtype
  let τ := ρ.comp j
  have hj : Continuous j := continuous_mirabolicLevi.comp continuous_subtype_val
  have hτ : IsSmooth τ := fun w => (hρ w).preimage hj
  have hl' : IsMirabolicWhittakerFunctional v τ l := by
    intro u w
    change l (ρ (mirabolicLevi (n + 1) Fv u.val) w) = _
    rw [← mirabolicUnipotentInclusion_levi u, hl, upperUnipotentWhittakerCharacter_levi]
  obtain ⟨w, hw⟩ := ih τ hτ l hl' w₀ _ (hf.fiber v S)
  have hlf (u : Gn.N (n + 1) Fv) (q : mirabolicSubgroup (n + 1) Fv) :
      l (τ (mirabolicUnipotentInclusion n Fv u * q) w) =
        (upperUnipotentWhittakerCharacter v (n + 1) u).val • l (τ q w) := by
    rw [map_mul, Module.End.mul_apply, hl']
  have hrf (u : Gn.N (n + 1) Fv) (q : mirabolicSubgroup (n + 1) Fv) :
      f ((mirabolicUnipotentInclusion n Fv u * q).val * S) • l w₀ =
        (upperUnipotentWhittakerCharacter v (n + 1) u).val • (f (q.val * S) • l w₀) := by
    change f ((u.val * q.val) * S) • l w₀ = _
    rw [mul_assoc, hf.2.1, mul_smul]
  have hall (q : mirabolicSubgroup (n + 1) Fv) : l (τ q w) = f (q.val * S) • l w₀ :=
    congrFun (eq_of_mirabolic_covariant_eq_levi (upperUnipotentWhittakerCharacter v (n + 1))
      (f := fun p => l (τ p w)) (g := fun p => f (p.val * S) • l w₀)
      hlf hrf (fun A => congrFun hw A)) q
  refine ⟨ρ (mirabolicLevi (n + 1) Fv S⁻¹) w, fun q => ?_⟩
  change l (ρ (mirabolicLevi (n + 1) Fv (q.val * S))
    (ρ (mirabolicLevi (n + 1) Fv S⁻¹) w)) = _
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
  exact hall q

private theorem mirabolicCompactTestRealization_step
    (ih : MirabolicScaledTestRealization v n V W) :
    MirabolicScaledTestRealization v (n + 1) V W := by
  intro ρ hρ l hl w₀ f hf
  have hfcopy := hf
  obtain ⟨_, _, C, hC, hcov⟩ := hfcopy
  obtain ⟨U, hU, hU1, hright⟩ := hf.exists_right_neighborhood v
  let D : Set (Fin (n + 1) → Fv) := lastMatrixRow '' C
  have hD : IsCompact D := hC.image continuous_lastMatrixRow
  let e := mirabolicWhittakerEvaluation v ρ l
  refine exists_from_compact_row_cuts e lastMatrixRow (fun A => f A • l w₀) D hD ?_ ?_
  · intro A hA
    suffices f A = 0 by simp only [this, zero_smul]
    by_contra h
    obtain ⟨u, c, hc, hu⟩ := hcov A h
    exact hA ⟨c, hc, by rw [hu]; exact
      (lastMatrixRow_mirabolic_mul (mirabolicUnipotentInclusion n Fv u).prop c).symm⟩
  · intro x hx
    obtain ⟨A, _, rfl⟩ := hx
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), lastMatrixRow A j ≠ 0 := by
      by_contra! h
      exact lastMatrixRow_ne_zero A (funext h)
    let Y : Set (Fin (n + 1) → Fv) := {r | r j ≠ 0}
    let x : Y := ⟨lastMatrixRow A, hj⟩
    let S := lastRowSection j x
    obtain ⟨w, hw⟩ := exists_mirabolic_matching_fiber v ih ρ hρ l w₀ hl f hf S
    let W : Set (Gn (n + 1) Fv) := {B | ρ (mirabolicLevi (n + 1) Fv B) w = w}
    have hW : IsOpen W := (hρ w).preimage continuous_mirabolicLevi
    let T : Y → Gn (n + 1) Fv := fun y => S⁻¹ * lastRowSection j y
    have hT : Continuous T := (continuous_lastRowSection (F := Fv) j).const_mul S⁻¹
    let O : Set (Fin (n + 1) → Fv) := Subtype.val '' (T ⁻¹' (U ∩ W))
    have hY : IsOpen Y := isOpen_ne_fun (continuous_apply j) continuous_const
    have hO : IsOpen O :=
      hY.isOpenMap_subtype_val _ ((hU.inter hW).preimage hT)
    have hxO : lastMatrixRow A ∈ O := by
      refine ⟨x, ?_, rfl⟩
      change T x ∈ U ∩ W
      have hxT : T x = 1 := inv_mul_cancel S
      rw [hxT]
      exact ⟨hU1, by simp [W]⟩
    obtain ⟨c, hc⟩ :=
      exists_integerColumnCharacter_fiber_subset v _ (hO.mem_nhds hxO)
    let O' : Set (Fin (n + 1) → Fv) :=
      {y | integerColumnCharacter v c y = integerColumnCharacter v c (lastMatrixRow A)}
    refine ⟨O', w, integerColumnCharacter_fiber_open v c _, rfl, ?_, ?_⟩
    · intro B hB
      obtain ⟨y, hy, hey⟩ := hc hB
      let S' := lastRowSection j y
      have hr : lastMatrixRow B = lastMatrixRow S' :=
        hey.symm.trans (lastMatrixRow_lastRowSection j y).symm
      let q : mirabolicSubgroup (n + 1) Fv := ⟨B * S'⁻¹, (lastMatrixRow_eq_iff_mul_inv B S').1 hr⟩
      have heq : B = (q.val * S) * T y := by
        change B = ((B * S'⁻¹) * S) * (S⁻¹ * S')
        simp [mul_assoc]
      change T y ∈ U ∩ W at hy
      calc
        e w B = e w (q.val * S) := by
          rw [heq]
          change l (ρ (mirabolicLevi (n + 1) Fv ((q.val * S) * T y)) w) = _
          rw [map_mul, map_mul, Module.End.mul_apply, show
            ρ (mirabolicLevi (n + 1) Fv (T y)) w = w from hy.2]
          rfl
        _ = f (q.val * S) • l w₀ := hw q
        _ = f B • l w₀ := by rw [heq, hright _ _ hy.1]
    · exact exists_mirabolicWhittaker_row_cut v ρ hρ l hl c (lastMatrixRow A)

private theorem mirabolicScaledTestRealization_all (n : ℕ) :
    MirabolicScaledTestRealization v n V W := by
  induction n with
  | zero =>
    intro ρ hρ l hl w₀ f hf
    refine ⟨f 1 • w₀, funext fun A => ?_⟩
    have hA : A = 1 := by
      apply Units.ext
      ext i j
      exact Fin.elim0 i
    subst A
    simp [mirabolicWhittakerEvaluation_apply]
  | succ n ih => exact mirabolicCompactTestRealization_step v ih

/-- The scalar compact-test theorem is recovered by normalizing a vector
where the Whittaker functional is nonzero. -/
theorem mirabolicCompactTestRealization_all (n : ℕ) :
    MirabolicCompactTestRealization v n V := by
  intro ρ hρ l hn hl f hf
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hn
  change l w ≠ 0 at hw
  let w₀ := (l w)⁻¹ • w
  have h1 : l w₀ = 1 := by
    simp only [w₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  obtain ⟨z, hz⟩ := mirabolicScaledTestRealization_all v n ρ hρ l hl w₀ f hf
  exact ⟨z, by simpa only [h1, smul_eq_mul, mul_one] using hz⟩

/-- Compact-test realization with an arbitrary linear target and prescribed
value in the image of the covariant map. Unlike normalization by a scalar
functional, this transports every component of that value together. -/
theorem exists_compact_whittaker_test_smul
    (ρ : Representation ℂ (FinitePlaceGL (n + 1) v) V)
    (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] W)
    (hl : ∀ (u : Gn.N (n + 1) Fv) w, l (ρ u.val w) =
      (upperUnipotentWhittakerCharacter v (n + 1) u).val • l w)
    (w₀ : V) (f : Gn n Fv → ℂ) (hf : IsMirabolicCompactTest v f) :
    ∃ w, ∀ A : Gn n Fv, l (ρ (mirabolicLevi n Fv A).val w) = f A • l w₀ := by
  let σ := ρ.comp (mirabolicSubgroup (n + 1) Fv).subtype
  have hs : IsSmooth σ := fun w => (hρ w).preimage continuous_subtype_val
  have hls : IsMirabolicWhittakerFunctional v σ l := hl
  obtain ⟨w, hw⟩ := mirabolicScaledTestRealization_all v n σ hs l hls w₀ f hf
  exact ⟨w, fun A => congrFun hw A⟩

/-- Every genuine compact Whittaker test is the Levi restriction of an
actual Whittaker function of the given smooth local GL representation.
The same test can therefore be realized in two generic representations
without assuming a local Whittaker restriction injectivity theorem. -/
theorem exists_compact_whittaker_test
    (ρ : Representation ℂ (FinitePlaceGL (n + 1) v) V)
    (hρ : IsSmooth ρ) (l : V →ₗ[ℂ] ℂ) (hn : l ≠ 0)
    (hl : ∀ (u : Gn.N (n + 1) Fv) w, l (ρ u.val w) =
      (upperUnipotentWhittakerCharacter v (n + 1) u).val * l w)
    (f : Gn n Fv → ℂ) (hf : IsMirabolicCompactTest v f) :
    ∃ w, ∀ A : Gn n Fv, l (ρ (mirabolicLevi n Fv A).val w) = f A := by
  let σ := ρ.comp (mirabolicSubgroup (n + 1) Fv).subtype
  have hs : IsSmooth σ := fun w => (hρ w).preimage continuous_subtype_val
  have hls : IsMirabolicWhittakerFunctional v σ l := hl
  obtain ⟨w, hw⟩ := mirabolicCompactTestRealization_all (V := V) v n σ hs l hn hls f hf
  exact ⟨w, fun A => congrFun hw A⟩

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
