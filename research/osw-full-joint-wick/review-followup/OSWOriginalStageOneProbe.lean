import OSWActualNativeVacuum
import OSWRealHolomorphicExtensionProbe

/-! The original scalar OS II Theorem 4.1 in genuine relative coordinates.
The real correction retains all nonseparated chronological-flat tests.
Only the complex neighborhood is asserted here, not a full time or forward tube. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWAbsoluteNormalization OSWRealRelativePacket
open OSWLocalHolomorphicExtension

namespace OSWOriginalStageOne

abbrev RealGaps (k : ℕ) := Fin k × Fin 4 → ℝ
abbrev ComplexGaps (k : ℕ) := Fin k × Fin 4 → ℂ

def timeCoordinates {k : ℕ} (a : RealGaps k) : Fin k → ℝ := fun i => a (i,0)
def spaceCoordinates {k : ℕ} (a : RealGaps k) : Fin k → SpatialGap :=
  fun i => WithLp.toLp 2 fun j : Fin 3 => a (i,j.succ)

def strictRealGaps (k : ℕ) : Set (RealGaps k) :=
  {a | ∀ i : Fin k, 0 < a (i, 0)}

def relativeCoordinates {k : ℕ} (X : Tuples (k+1)) : RealGaps k :=
  fun w => X w.1.succ w.2 - X w.1.castSucc w.2

private def relativeCoordinateRead (k : ℕ) (i : Fin k) : RealGaps k →L[ℝ] Euclidean4 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun j : Fin 4 => ContinuousLinearMap.proj (i,j))

private def relativeToAbsolute (k : ℕ) : RealGaps k →L[ℝ] Tuples (k+1) :=
  ContinuousLinearMap.pi (fun j : Fin (k+1) =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), relativeCoordinateRead k i)

private theorem relativeToAbsolute_eq {k : ℕ} (a : RealGaps k) :
    relativeToAbsolute k a = OSWRealRelativePacket.accumulate 0 (timeCoordinates a) (spaceCoordinates a) := by
  funext j
  simp only [relativeToAbsolute, ContinuousLinearMap.pi_apply, sum_apply,
    OSWRealRelativePacket.accumulate, zero_add, prefixSum]
  apply Finset.sum_congr rfl
  intro i _
  ext d
  exact Fin.cases (by rfl) (fun _ => rfl) d

def realSlice {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) {k : ℕ} (a : RealGaps k) : ℂ :=
  actualRealSchwinger h (timeCoordinates a) (spaceCoordinates a)

theorem analytic_realSlice {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) (k : ℕ) :
    AnalyticOnNhd ℝ (realSlice h : RealGaps k → ℂ) (strictRealGaps k) := by
  let A := relativeToAbsolute k
  have hEq (a : RealGaps k) :
      correctedPhysicalDensity h (Nat.succ_pos k) (A a) = realSlice h a := by
    rw [show A a = _ from relativeToAbsolute_eq a, physicalDensity_eq_real_schwinger]
    obtain ⟨ht, hs⟩ := accumulate_original_gaps 0 (timeCoordinates a) (spaceCoordinates a)
    have htr : relativeTimes (OSWRealRelativePacket.accumulate 0 (timeCoordinates a) (spaceCoordinates a)) =
        timeCoordinates a := by
      funext i
      have e := congrArg (fun z : Fin k→ℂ => (z i).re) ht
      simpa only [timeGaps, relativeTimes, Complex.ofReal_re] using e
    rw [realSlice, htr, hs]
  intro a ha
  have hor : StrictMono (fun j => A a j 0) := by
    rw [show A a = _ from relativeToAbsolute_eq a]
    exact accumulate_strict 0 (timeCoordinates a) (spaceCoordinates a) ha
  have hc := correctedPhysicalDensity_analytic h (Nat.succ_pos k) (A a) hor
  exact (hc.comp (A.analyticAt a)).congr (Eventually.of_forall hEq)

private def strictRealPart {k : ℕ} (G : ComplexGaps k → ℂ) (a : RealGaps k) : ℂ := by
  classical
  exact if a ∈ strictRealGaps k then G (realIn a) else 0

/-- In every arity, a single holomorphic function on a neighborhood
of the real chronological relative chamber represents the original OS
distributions on all ordered tests and satisfies the joint real
factorial-growth estimate. The extension off that neighborhood is
not used. The formula is in absolute variables with the genuine
translation-invariant difference kernel, preserving the original
normalization of the absolute tests. -/
theorem corrected_OSII_theorem_4_1 {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (U : ∀ k : ℕ, Set (ComplexGaps k)) (G : ∀ k : ℕ, ComplexGaps k → ℂ),
      (∀ k, IsOpen (U k) ∧ AnalyticOnNhd ℂ (G k) (U k) ∧
        ∀ a ∈ strictRealGaps k, realIn a ∈ U k) ∧
      (∀ k (f : Test (k+1)), ChronologicalFlat f →
        Integrable (fun X => strictRealPart (G k) (relativeCoordinates X) * f X) ∧
          F (k+1) (fun _ => PUnit.unit) f =
            ∫ X, strictRealPart (G k) (relativeCoordinates X) * f X) ∧
      ∃ (M B : ℕ) (A C : ℝ), 0 < M ∧ 0 < A ∧ 0 < C ∧
        ∀ k (a : RealGaps k), a ∈ strictRealGaps k →
          ‖G k (realIn a)‖ ≤ A*C^k*(k.factorial:ℝ)^B*
            (relativeActualGrowthFactor (timeCoordinates a) (spaceCoordinates a))^(M*k) := by
  classical
  choose U G hU hGa hGe using fun k => complex_neighborhood (analytic_realSlice h k)
  have strictPartEq {k : ℕ} (a : RealGaps k) : strictRealPart (G k) a = realSlice h a := by
    by_cases ha : a ∈ strictRealGaps k
    · simpa only [strictRealPart, ite_eq_left ha] using (hGe k a ha).2
    · have ht : ¬ (∀ i, 0 < timeCoordinates a i) := ha
      simp [strictRealPart, realSlice, actualRealSchwinger, ha, ht]
  obtain ⟨hTest,M,B,A,C,hM,hA,hC,hGrowth⟩ := corrected_OS_real_slice h
  refine ⟨U,G,fun k => ⟨hU k,hGa k,fun a ha => (hGe k a ha).1⟩,?_,?_⟩
  · intro k f hf
    have hEq : (fun X => strictRealPart (G k) (relativeCoordinates X) * f X) =
        fun X => actualRealSchwinger h (relativeTimes X) (spaceGaps X) * f X := by
      funext X
      rw [strictPartEq]
      rfl
    simpa only [hEq] using hTest k f hf
  · refine ⟨M,B,A,C,hM,hA,hC,fun k a ha => ?_⟩
    rw [(hGe k a ha).2]
    exact hGrowth k (timeCoordinates a) (spaceCoordinates a) ha

#print axioms corrected_OSII_theorem_4_1
end OSWOriginalStageOne
