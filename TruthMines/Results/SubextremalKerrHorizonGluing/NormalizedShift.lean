module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalTorsion
public import TruthMines.Results.SubextremalKerrHorizonGluing.NullTransportIdentity

/-!
# Exact normalized shift equation on the null chart

Subtracting the logarithmic lapse derivative avoids the mixed lapse
term in the primitive of the linearized stationary constraint.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness Optics

def opticalBase (J : DoubleNullJetData4) : Base := ⟨J.Ω₀,J.g22,J.g23,J.g33⟩

lemma Vacuum.opticalChart {J : DoubleNullJetData4} (h : Vacuum J)
    (hp : JetDataProjInvOn4 strip J) : (opticalBase J).Chart strip := by
  exact ⟨isOpen_cylH4 _ _,h.cd.hΩ₀.of_le (by norm_num),h.cd.hg22.of_le (by norm_num),
    h.cd.hg23.of_le (by norm_num),h.cd.hg33.of_le (by norm_num),
    h.lapse,h.det,fun z hz=>⟨(hp z hz).1,(hp z hz).2.1,(hp z hz).2.2.1,(hp z hz).2.2.2.1⟩⟩

def normalizedShift (A : Base) (P : Vec4→ℝ) (i : Fin 4) (z : Vec4) :=
  P z/(4*A.Ω z^2)-A.logD i z

lemma normalizedShift_eq {A : Base} {U : Set Vec4} {z : Vec4}
    (h : A.Chart U) (hz : z∈U) (P : Vec4→ℝ) (i : Fin 4)
    (u v : Vec4→ℝ)
    (he : ricci4 (jetDoubleNullMetric4 A.jet) z 1 i =
      A.div i u v z-pderiv4 i (A.tr 1) z+A.tr 1 z*A.logD i z-pderiv4 1 (A.logD i) z)
    (hp : DifferentiableAt ℝ P z)
    (hy : pderiv4 1 P z=A.drift z*P z-4*A.Ω z^2*ricci4 (jetDoubleNullMetric4 A.jet) z 1 i) :
    pderiv4 1 (normalizedShift A P i) z=
      -(A.tr 1 z)*(P z/(4*A.Ω z^2)+A.logD i z)+pderiv4 i (A.tr 1) z-
        A.div i u v z := by
  have hd := (h.cd.contDiffAt (h.op.mem_nhds hz)).differentiableAt (by decide)
  have hn := (h.pos _ hz).ne'
  have hf : DifferentiableAt ℝ (fun w=>P w/(4*A.Ω w^2)) z :=
    diffAt_div4 hp ((hd.pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
  have hl := (h.diff hz i).1
  unfold normalizedShift
  rw [pderiv4_sub hf hl,pderiv4_div_four_sq hp hd hn,hy,he,Base.drift_eq]
  field_simp [hn]
  ring

lemma Vacuum.normalizedShift_x {J : DoubleNullJetData4} (h : Vacuum J)
    (hp : JetDataProjInvOn4 strip J) {z : Vec4} (hz : z∈strip) (hz0 : z 0=0) :
    let A := opticalBase J
    pderiv4 1 (normalizedShift A (stage1P2 J) 2) z =
      -(A.tr 1 z)*(stage1P2 J z/(4*A.Ω z^2)+A.logD 2 z)+pderiv4 2 (A.tr 1) z-
      A.div 2 (A.xx 1) (A.yx 1) z := by
  dsimp only
  have hA := h.opticalChart hp
  have ho := (isOpen_cylH4 _ _).mem_nhds hz
  have hd {f : Vec4→ℝ} (hf : ContDiffOn ℝ (3:WithTop ℕ∞) f strip) :=
    (hf.contDiffAt ho).differentiableAt (by norm_num)
  have hP : DifferentiableAt ℝ (stage1P2 J) z :=
    ((hd h.cd.hg22).fun_mul (hd h.cd.hb12) |>.add ((hd h.cd.hg23).fun_mul (hd h.cd.hb13))).neg
  exact normalizedShift_eq hA hz _ _ _ _ (hA.ricci_x hz) hP ((h.shift hz hz0).1)

lemma Vacuum.normalizedShift_y {J : DoubleNullJetData4} (h : Vacuum J)
    (hp : JetDataProjInvOn4 strip J) {z : Vec4} (hz : z∈strip) (hz0 : z 0=0) :
    let A := opticalBase J
    pderiv4 1 (normalizedShift A (stage1P3 J) 3) z =
      -(A.tr 1 z)*(stage1P3 J z/(4*A.Ω z^2)+A.logD 3 z)+pderiv4 3 (A.tr 1) z-
      A.div 3 (A.xy 1) (A.yy 1) z := by
  dsimp only
  have hA := h.opticalChart hp
  have ho := (isOpen_cylH4 _ _).mem_nhds hz
  have hd {f : Vec4→ℝ} (hf : ContDiffOn ℝ (3:WithTop ℕ∞) f strip) :=
    (hf.contDiffAt ho).differentiableAt (by norm_num)
  have hP : DifferentiableAt ℝ (stage1P3 J) z :=
    ((hd h.cd.hg23).fun_mul (hd h.cd.hb12) |>.add ((hd h.cd.hg33).fun_mul (hd h.cd.hb13))).neg
  exact normalizedShift_eq hA hz _ _ _ _ (hA.ricci_y hz) hP ((h.shift hz hz0).2)

end TruthMines.SubextremalKerrHorizonGluing.Pulse
