module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceFaceDetours

/-!
# Direct charge slots of a heptagon and a decagon

Two clean pentagons cannot share any vertex if an octagon is absent. Thus
their length-four detours are compatible and the octagon-free direct
receivers cannot select respectively three or two of those detours.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles
namespace CyclicNeighbors

variable {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G)

def IsCubicFace (d : G.Dart) : Prop :=
  ∀ e, R.faceStep.SameCycle d e → Function.minimalPeriod (⇑R.next) e = 3

theorem three_dart_rotation {a b : G.Dart}
    (hP : Function.minimalPeriod (⇑R.next) a = 3) (hS : R.next.SameCycle a b) :
    b = a ∨ R.next a = b ∨ R.next b = a := by
  let _ : MulAction (Equiv.Perm G.Dart) G.Dart :=
    { smul := fun f d => f d
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  obtain ⟨k, hk⟩ := hS
  have ht := MulAction.zpow_smul_mod_minimalPeriod R.next a k
  change (R.next ^ (k % (Function.minimalPeriod (⇑R.next) a : ℤ))) a = (R.next ^ k) a at ht
  rw [hP] at ht
  have hOrbit : (R.next ^ (k % 3)) a = b := ht.trans hk
  have hl : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
    have h₁ : 0 ≤ k % 3 := Int.emod_nonneg _ (by decide)
    have h₂ : k % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    omega
  rcases hl with h | h | h
  · left
    simpa [h] using hOrbit.symm
  · right; left
    simpa [h] using hOrbit
  · right; right
    have hPow : (R.next ^ (2 : ℕ)) a = b := by
      rw [h] at hOrbit
      exact (congrArg (fun f : Equiv.Perm G.Dart => f a) (zpow_natCast R.next 2).symm).trans hOrbit
    rw [← hPow]
    have hMin : (⇑R.next)^[3] a = a := by rw [← hP]; exact Function.iterate_minimalPeriod
    rw [pow_two, Equiv.Perm.mul_apply]
    exact hMin

theorem clean_pentagon_avoids_other_pentagon (hR : R.IsPolyhedral) (hNo8 : ¬ HasCycleLength G 8)
    {d e : G.Dart} (hD : R.faceSize d = 5) (hE : R.faceSize e = 5)
    (hDclean : R.IsCubicFace d) (hDiff : ¬ R.faceStep.SameCycle d e)
    (v : V) (hVd : R.faceHasVertex d v) : ¬ R.faceHasVertex e v := by
  rintro ⟨b, hB, hb⟩
  obtain ⟨a, hA, ha⟩ := hVd
  have hs := R.orbitOnTail a b (ha.trans hb.symm)
  have hFa := (R.faceSize_sameCycle hA).symm.trans hD
  have hFb := (R.faceSize_sameCycle hB).symm.trans hE
  rcases R.three_dart_rotation (hDclean a hA) hs with rfl | h | h
  · exact hDiff (hA.trans hB.symm)
  · have ha' := R.faceDart_sameCycle 1 a.symm
    change R.faceStep.SameCycle a.symm (R.faceStep a.symm) at ha'
    rw [R.faceStep_symm, h] at ha'
    exact hNo8 (R.adjacent_pentagons_C8 hR a hFa ((R.faceSize_sameCycle ha').trans hFb))
  · have hb' := R.faceDart_sameCycle 1 b.symm
    change R.faceStep.SameCycle b.symm (R.faceStep b.symm) at hb'
    rw [R.faceStep_symm, h] at hb'
    exact hNo8 (R.adjacent_pentagons_C8 hR b hFb ((R.faceSize_sameCycle hb').trans hFa))

theorem distinct_boundary_edges_have_distinct_opposite_faces (hR : R.IsPolyhedral)
    {e f : G.Dart} (hE : 3 ≤ R.faceSize e)
    (hS : R.faceStep.SameCycle e f) (hNe : e ≠ f) :
    ¬ R.faceStep.SameCycle e.symm f.symm := by
  intro h
  have hNo := R.face_step_other_side_distinct hR e hE
  have hMeet {v : V} (hD : R.faceHasVertex e v) (hF : R.faceHasVertex e.symm v) :
      v = e.fst ∨ v = e.snd :=
    R.face_meet_only_at_spoke e hR hNo (Equiv.Perm.SameCycle.refl _ _) (Equiv.Perm.SameCycle.refl _ _) hD hF
  have hf0 := hMeet ((R.faceHasVertex_congr hS).2 (R.faceContains_dart_tail f))
      ((R.faceHasVertex_congr h).2 (R.faceContains_dart_head f.symm))
  have hf1 := hMeet ((R.faceHasVertex_congr hS).2 (R.faceContains_dart_head f))
      ((R.faceHasVertex_congr h).2 (R.faceContains_dart_tail f.symm))
  rcases hf0 with h00 | h01 <;> rcases hf1 with h10 | h11
  · exact f.adj.ne (h00.trans h10.symm)
  · exact hNe ((SimpleGraph.Dart.ext f e (Prod.ext h00 h11)).symm)
  · have he : f = e.symm := SimpleGraph.Dart.ext f e.symm (Prod.ext h01 h10)
    exact hNo (he ▸ hS)
  · exact f.adj.ne (h01.trans h11.symm)

theorem clean_pentagon_detours_cycle (hR : R.IsPolyhedral) (hNo8 : ¬ HasCycleLength G 8)
    (d : G.Dart) (hLen : 3 ≤ R.faceSize d) (pick : G.Dart → Bool)
    (hPent : ∀ e ∈ (R.faceCycleWalk d).darts, pick e = true →
      R.faceSize e.symm = 5 ∧ R.IsCubicFace e.symm) :
    HasCycleLength G (R.faceSize d + 3 * (R.faceCycleWalk d).darts.countP pick) := by
  apply R.boundary_pentagon_detours_cycle hR d hLen pick (fun e he hp => (hPent e he hp).1)
  intro e he f hf hn hpE hpF v hv
  have hSe := R.mem_faceCycleWalk_darts_sameCycle he
  have hSf := R.mem_faceCycleWalk_darts_sameCycle hf
  have hs : R.faceStep.SameCycle e f := hSe.symm.trans hSf
  have hLenE := R.faceSize_sameCycle hSe
  have hDiff := R.distinct_boundary_edges_have_distinct_opposite_faces hR (by omega) hs hn
  exact R.clean_pentagon_avoids_other_pentagon hR hNo8 (hPent e he hpE).1 (hPent f hf hpF).1
    (hPent e he hpE).2 hDiff v hv

theorem three_clean_pentagons_on_heptagon_C16 (hR : R.IsPolyhedral) (hNo8 : ¬ HasCycleLength G 8)
    (d : G.Dart) (hLen : R.faceSize d = 7) (pick : G.Dart → Bool)
    (hPent : ∀ e ∈ (R.faceCycleWalk d).darts, pick e = true →
      R.faceSize e.symm = 5 ∧ R.IsCubicFace e.symm)
    (hCount : (R.faceCycleWalk d).darts.countP pick = 3) : HasCycleLength G 16 := by
  simpa [hLen, hCount] using R.clean_pentagon_detours_cycle hR hNo8 d (by omega) pick hPent

theorem two_clean_pentagons_on_decagon_C16 (hR : R.IsPolyhedral) (hNo8 : ¬ HasCycleLength G 8)
    (d : G.Dart) (hLen : R.faceSize d = 10) (pick : G.Dart → Bool)
    (hPent : ∀ e ∈ (R.faceCycleWalk d).darts, pick e = true →
      R.faceSize e.symm = 5 ∧ R.IsCubicFace e.symm)
    (hCount : (R.faceCycleWalk d).darts.countP pick = 2) : HasCycleLength G 16 := by
  simpa [hLen, hCount] using R.clean_pentagon_detours_cycle hR hNo8 d (by omega) pick hPent

end CyclicNeighbors
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
