module

public import Mathlib.Tactic.Group
public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceCorner

/-!
# A pentagon cannot give a heavy transfer to an eleven-face

At a cubic vertex of the shared edge the three faces have sizes eleven,
six and five. The six comes from the other edge in the same pentagon.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

theorem faceSize_sameCycle {d e : G.Dart} (h : R.faceStep.SameCycle d e) :
    R.faceSize d = R.faceSize e := by
  obtain ⟨k, hk⟩ := h
  rw [faceSize, faceSize, Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change (⇑R.faceStep)^[n] d = d ↔ (⇑R.faceStep)^[n] e = e
  simp only [← R.faceDart_eq_iterate, R.faceDart_eq_pow, ← hk]
  have hComm : R.faceStep ^ n * R.faceStep ^ k = R.faceStep ^ k * R.faceStep ^ n := by group
  rw [← Equiv.Perm.mul_apply, hComm, Equiv.Perm.mul_apply]
  exact ((R.faceStep ^ k).injective.eq_iff).symm

theorem pentagon_eleven_unique_nonhex_neighbor_C16 (hR : R.IsPolyhedral) (d : G.Dart)
    (hP : R.faceSize d = 5) (hL : R.faceSize d.symm = 11)
    (hCubic : R.next (R.next (R.next d)) = d)
    (hHex : ∀ e : G.Dart, R.faceStep.SameCycle d e → e ≠ d → R.faceSize e.symm = 6) :
    HasCycleLength G 16 := by
  let e := R.next d
  let f := R.next e
  have ht : f.fst = d.fst := (R.preservesTail e).trans (R.preservesTail d)
  have hf : R.faceStep f.symm = d := by rw [R.faceStep_symm]; exact hCubic
  have he : R.faceStep e.symm = f := R.faceStep_symm e
  have hInP : R.faceStep.SameCycle d f.symm := by
    have h := R.faceDart_sameCycle 1 f.symm
    change R.faceStep.SameCycle f.symm (R.faceStep f.symm) at h
    rw [hf] at h
    exact h.symm
  have hP' : R.faceSize f.symm = 5 := (R.faceSize_sameCycle hInP).symm.trans hP
  have hne : f.symm ≠ d := by
    intro h
    have hf' : f.snd = d.fst := congrArg (fun d : G.Dart => d.fst) h
    exact f.adj.ne (ht.trans hf'.symm)
  have hF := hHex f.symm hInP hne
  rw [SimpleGraph.Dart.symm_symm] at hF
  have hInH : R.faceStep.SameCycle e.symm f := by
    have h := R.faceDart_sameCycle 1 e.symm
    change R.faceStep.SameCycle e.symm (R.faceStep e.symm) at h
    rwa [he] at h
  have hH : R.faceSize e.symm = 6 := (R.faceSize_sameCycle hInH).trans hF
  have h₀₁ : ¬ R.faceStep.SameCycle d.symm e.symm := by
    intro h
    have hs := R.faceSize_sameCycle h
    omega
  have h₁₂ : ¬ R.faceStep.SameCycle e.symm f.symm := by
    intro h
    have hs := R.faceSize_sameCycle h
    omega
  have h₂₀ : ¬ R.faceStep.SameCycle f.symm d.symm := by
    intro h
    have hs := R.faceSize_sameCycle h
    omega
  exact R.trivalent_corner_has_C16 hR d e f rfl rfl hCubic h₀₁ h₁₂ h₂₀
    (by omega) (by omega) (by omega) (by omega)

theorem eleven_receiver_no_heavy_pentagon (hR : R.IsPolyhedral) (d : G.Dart)
    (hP : R.faceSize d = 5) (hL : R.faceSize d.symm = 11)
    (hCubic : R.next (R.next (R.next d)) = d) (hNo : ¬ HasCycleLength G 16) :
    ¬ (∀ e : G.Dart, R.faceStep.SameCycle d e → e ≠ d → R.faceSize e.symm = 6) :=
  fun hHex => hNo (R.pentagon_eleven_unique_nonhex_neighbor_C16 hR d hP hL hCubic hHex)

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
