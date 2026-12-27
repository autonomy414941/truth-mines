module

public import TruthMines.Results.SubextremalKerrHorizonGluing.StereoJetInvolution

/-!
# Exact representatives of the native incoming cut data

Only the four intrinsic optical fields are taken from the entire
collar. The nine prescribed incoming transverse data are frozen at
the native cut; the nonprescribed transverse fields vanish in this
auxiliary representation. The stereographic compatibility on the
cut therefore suffices to represent every required datum.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

def freezeIncomingJet (a : ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀ := J.Ω₀
  g22 := J.g22
  g23 := J.g23
  g33 := J.g33
  b12 := J.b12 ∘ initSlice4 a
  b13 := J.b13 ∘ initSlice4 a
  k22 := J.k22 ∘ initSlice4 a
  k23 := J.k23 ∘ initSlice4 a
  k33 := J.k33 ∘ initSlice4 a
  w1 := J.w1 ∘ initSlice4 a
  h22 := J.h22 ∘ initSlice4 a
  h23 := J.h23 ∘ initSlice4 a
  h33 := J.h33 ∘ initSlice4 a
  w2 := J.w2 ∘ initSlice4 a

lemma freezeIncoming_cd {a l u : ℝ} {r : ℕ} {J : DoubleNullJetData4}
    (ha : a∈Ioo l u) (hJ : JetDataContDiffOn4 r l u J) :
    JetDataContDiffOn4 r l u (freezeIncomingJet a J) := by
  have hf {f : Vec4→ℝ} (h : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) f (cylH4 l u)) :
      ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) (f ∘ initSlice4 a) (cylH4 l u) :=
    h.comp (contDiff_initSlice4 a).contDiffOn (fun _ hz=>initSlice4_mem_cylH4 ha hz)
  exact ⟨hJ.hΩ₀,hJ.hg22,hJ.hg23,hJ.hg33,hf hJ.hb12,hf hJ.hb13,hf hJ.hk22,hf hJ.hk23,
    hf hJ.hk33,hf hJ.hw1,contDiffOn_const,contDiffOn_const,hf hJ.hh22,hf hJ.hh23,hf hJ.hh33,
    hf hJ.hw2,contDiffOn_const,contDiffOn_const,contDiffOn_const⟩

lemma freezeIncoming_proj {a l u : ℝ} {J : DoubleNullJetData4}
    (hJ : JetDataProjInvOn4 (cylH4 l u) J) :
    JetDataProjInvOn4 (cylH4 l u) (freezeIncomingJet a J) := by
  intro z hz
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := hJ z hz
  exact ⟨h₀,h₁,h₂,h₃,by simp [freezeIncomingJet],by simp [freezeIncomingJet],by simp [freezeIncomingJet],
    by simp [freezeIncomingJet],by simp [freezeIncomingJet],by simp [freezeIncomingJet],rfl,rfl,
    by simp [freezeIncomingJet],by simp [freezeIncomingJet],by simp [freezeIncomingJet],
    by simp [freezeIncomingJet],rfl,rfl,rfl⟩

lemma initSlice4_stereo (a : ℝ) (z : Vec4) :
    initSlice4 a (stereoTransition4 z)=stereoTransition4 (initSlice4 a z) := by
  ext i; fin_cases i <;> simp [initSlice4_eq_mkVec4,stereoTransition4]

theorem freezeIncoming_stereo {a l u : ℝ} {J : Bool→DoubleNullJetData4}
    (ha : a∈Ioo l u)
    (h₀ : ∀ z∈annulusCylH4 l u (1/4),
      (J true).Ω₀ z=(stereoPullbackJetData4 (J false)).Ω₀ z ∧
      (J true).g22 z=(stereoPullbackJetData4 (J false)).g22 z ∧
      (J true).g23 z=(stereoPullbackJetData4 (J false)).g23 z ∧
      (J true).g33 z=(stereoPullbackJetData4 (J false)).g33 z)
    (h₁ : ∀ z∈annulusCylH4 l u (1/4),z 0=0→z 1=a→
      (J true).b12 z=(stereoPullbackJetData4 (J false)).b12 z ∧
      (J true).b13 z=(stereoPullbackJetData4 (J false)).b13 z ∧
      (J true).k22 z=(stereoPullbackJetData4 (J false)).k22 z ∧
      (J true).k23 z=(stereoPullbackJetData4 (J false)).k23 z ∧
      (J true).k33 z=(stereoPullbackJetData4 (J false)).k33 z ∧
      (J true).w1 z=(stereoPullbackJetData4 (J false)).w1 z ∧
      (J true).h22 z=(stereoPullbackJetData4 (J false)).h22 z ∧
      (J true).h23 z=(stereoPullbackJetData4 (J false)).h23 z ∧
      (J true).h33 z=(stereoPullbackJetData4 (J false)).h33 z ∧
      (J true).w2 z=(stereoPullbackJetData4 (J false)).w2 z) :
    JetDataEqOn4 (annulusCylH4 l u (1/4))
      (freezeIncomingJet a (J true)) (stereoPullbackJetData4 (freezeIncomingJet a (J false))) := by
  intro z hz
  let w := initSlice4 a z
  have hw : w∈annulusCylH4 l u (1/4) := ⟨initSlice4_mem_cylH4 ha hz.1,by simpa [w,initSlice4_eq_mkVec4] using hz.2⟩
  have h₁' := h₁ w hw (by simp [w,initSlice4_eq_mkVec4]) (by simp [w,initSlice4_eq_mkVec4])
  obtain ⟨h0,h1,h2,h3⟩ := h₀ z hz
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9⟩ := h₁'
  have hj22 : stereoJac22 w=stereoJac22 z := by simp [stereoJac22,w,initSlice4_eq_mkVec4]
  have hj23 : stereoJac23 w=stereoJac23 z := by simp [stereoJac23,w,initSlice4_eq_mkVec4]
  have hj33 : stereoJac33 w=stereoJac33 z := by simp [stereoJac33,w,initSlice4_eq_mkVec4]
  have hi22 : stereoInvJac22 w=stereoInvJac22 z := by simp [stereoInvJac22,w,initSlice4_eq_mkVec4]
  have hi23 : stereoInvJac23 w=stereoInvJac23 z := by simp [stereoInvJac23,w,initSlice4_eq_mkVec4]
  have hi33 : stereoInvJac33 w=stereoInvJac33 z := by simp [stereoInvJac33,w,initSlice4_eq_mkVec4]
  have hτ : stereoTransition4 w=initSlice4 a (stereoTransition4 z) := (initSlice4_stereo a z).symm
  refine ⟨h0,h1,h2,h3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k0
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k1
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k2
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k3
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k4
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k5
  · simp [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3]
  · simp [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3]
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k6
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k7
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k8
  · simpa only [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,hτ,hj22,hj23,hj33,
      hi22,hi23,hi33,w] using k9
  · simp [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3]
  · simp [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3]
  · simp [freezeIncomingJet,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3]

lemma freezeIncoming_at_cut (J : DoubleNullJetData4) {a : ℝ} {z : Vec4}
    (h0 : z 0=0) (h1 : z 1=a) :
    ∀ i : Fin 19, i≠10→i≠11→i≠16→i≠17→i≠18→
      jetComponent (freezeIncomingJet a J) i z=jetComponent J i z := by
  have he : initSlice4 a z=z := by ext i; fin_cases i <;> simp [initSlice4_eq_mkVec4,h0,h1]
  intro i hi0 hi1 hi2 hi3 hi4
  fin_cases i <;> simp_all [jetComponent,freezeIncomingJet,Function.comp_def,he]

end TruthMines.SubextremalKerrHorizonGluing.Collar

