module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickHamiltonianPhase
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneLogarithm

/-! # The analytic boundary is exactly the global Stone evolution of the transfer logarithm

Comparing on the dense range of the genuine logarithmic resolvent identifies the
actual boundary operators, not only the energy distribution of individual vectors.
This holds with no assumption of a spectral gap or invertibility of the full transfer.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open CyclicSpectrum ComplexTime StoneEvolution LogHamiltonian
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For every continuation of the actual positive-time samples, its imaginary boundary
intertwines the ambient space with the original logarithmic Hamiltonian's unique Stone
group on precisely the orthogonal complement of the discarded transfer kernel. -/
def IsSampledBoundary (T : H →L[ℂ] H) (U : AddChar ℝ (T.kerᗮ ≃ₗᵢ[ℂ] T.kerᗮ)) : Prop :=
  ∀ B : ℂ → H →L[ℂ] H, IsSupportedHolomorphicSemigroup B →
    (∀ n : ℕ, B ((n+1:ℕ):ℂ) = T^(n+1)) →
    ∀ (t : ℝ) (x : H), (U t (T.kerᗮ.orthogonalProjectionOnto x) : H) = B ((t:ℂ)*Complex.I) x

variable (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

include hT hn in
theorem stone_is_sampled_boundary (A : T.kerᗮ →ₗ.[ℂ] T.kerᗮ)
    (hA : IsLogHamiltonian T (boundedLogResolvent T hT hn) A)
    (U : AddChar ℝ (T.kerᗮ ≃ₗᵢ[ℂ] T.kerᗮ)) (hU : IsHamiltonianDynamics A U) :
    IsSampledBoundary T U := by
  intro B hB hdiscrete
  let K := T.kerᗮ
  let R := boundedLogResolvent T hT hn
  have hR := boundedLogResolvent_positive T hT hn
  have hr := norm_boundedLogResolvent T hT hn
  have eq (z : ℂ) (hz : z ∈ closedHalf) (x : H) : B z x = evolution T hT hn z x := by
    exact (evolution_agreement T hT hn (ContinuousLinearMap.id ℂ H) B hB
      (fun n y => by rw [hdiscrete n]; rfl) x hz).symm
  have hk (x : H) : B 0 x = 0 ↔ T x = 0 := by
    rw [eq 0 zero_mem_half]
    exact evolution_kernel T hT hn x
  obtain ⟨supp,hProj⟩ := boundary_orthogonal_projection hB hk
  let boundaryOn (S : Submodule ℂ H) : Prop := ∃ V : AddChar ℝ (S ≃ₗᵢ[ℂ] S),
    (∀ x, Continuous fun t : ℝ => V t x) ∧
    ∀ (t : ℝ) (x : S), (V t x : H) = B ((t:ℂ)*Complex.I) x
  have h0 : boundaryOn (fixedSpace (B 0)) := hB.2.2.2.2.2
  obtain ⟨V,_,act⟩ : boundaryOn K := Eq.mp (congrArg boundaryOn supp) h0
  obtain ⟨P,hP,hp,hi,graph⟩ := exists_positive_resolvent A hA.1 hA.2.2.2.1
  have dense : DenseRange P := (fromResolvent_selfAdjoint P hi hP.isSelfAdjoint).dense_domain
  have inter (y : K) : (P y : H) = R (y:H) := by
    have eg : P (P y + (y-P y)) = P y := by congr 1; abel
    have hh := (hA.2.2.2.2.1 _ _).mp ((graph _ _).mp eg)
    calc
      _ = R ((P y : H) + ((y-P y : K):H)) := hh.symm
      _ = R (y:H) := by congr 1; change (P y : H) + ((y:H)-(P y:H)) = _; abel
  have same (t : ℝ) (y : K) : V t y = extended P hP hp dense t y := by
    refine dense.induction_on y (p:=fun u => V t u = extended P hP hp dense t u)
      (isClosed_eq (V t).continuous (extended P hP hp dense t).continuous) ?_
    intro u
    have ht : (t:ℂ)*Complex.I ∈ closedHalf := by change 0 ≤ ((t:ℂ)*Complex.I).re; simp
    apply Subtype.ext
    calc
      (V t (P u) : H) = B ((t:ℂ)*Complex.I) (P u) := act t (P u)
      _ = evolution T hT hn ((t:ℂ)*Complex.I) (R (u:H)) := by rw [eq _ ht, inter]
      _ = weighted R hR hr t (u:H) := evolution_imaginary_resolvent T hT hn t u
      _ = (weighted P hP hp t u : H) :=
        (intertwines_calculus P hP hp R hR hr K.subtypeL inter (phase t) u).symm
      _ = (extended P hP hp dense t (P u) : H) := by rw [extended_resolvent]
  have deriv (y z : K) : HasDerivAt (fun t : ℝ => V t y) ((-Complex.I) • z) 0 ↔ (y,z) ∈ A.graph := by
    have e : (fun t : ℝ => V t y) = fun t : ℝ => extended P hP hp dense t y := funext fun t => same t y
    rw [e]
    exact (derivative_graph_iff P hP hp dense hi y z).trans (graph y z)
  have eVU := equal_of_same_hamiltonian A hA.1 V U deriv hU.2.1
  intro t x
  have ht : (t:ℂ)*Complex.I ∈ closedHalf := by change 0 ≤ ((t:ℂ)*Complex.I).re; simp
  calc
    (U t (K.orthogonalProjectionOnto x) : H) = B ((t:ℂ)*Complex.I) (K.starProjection x) := by
      rw [← eVU]; exact act t _
    _ = B ((t:ℂ)*Complex.I) (B 0 x) := by rw [hProj]
    _ = B ((t:ℂ)*Complex.I) x := by
      simpa only [add_zero,mul_apply_eq_comp] using (DFunLike.congr_fun (hB.2.1 ((t:ℂ)*Complex.I) ht 0 zero_mem_half) x).symm

/-- A simultaneous existence and uniqueness theorem, not an assumed correspondence:
the unbounded logarithm and its unitary group are canonical, and every holomorphic
interpolation of the discrete operator experiments has that very group as its boundary. -/
theorem global_wick_stone :
    ∃! A : T.kerᗮ →ₗ.[ℂ] T.kerᗮ, IsLogHamiltonian T (boundedLogResolvent T hT hn) A ∧
      ∃! U : AddChar ℝ (T.kerᗮ ≃ₗᵢ[ℂ] T.kerᗮ), IsHamiltonianDynamics A U ∧ IsSampledBoundary T U := by
  obtain ⟨A,⟨hA,U,hU,uniqueU⟩,uniqueA⟩ := global_log_stone T hT hn
  refine ⟨A,⟨hA,U,⟨hU,stone_is_sampled_boundary T hT hn A hA U hU⟩,?_⟩,?_⟩
  · exact fun V hV => uniqueU V hV.1
  · intro C hC
    obtain ⟨V,hV,hVuniq⟩ := hC.2
    exact uniqueA C ⟨hC.1,V,hV.1,fun W hW =>
      hVuniq W ⟨hW,stone_is_sampled_boundary T hT hn C hC.1 W hW⟩⟩

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
