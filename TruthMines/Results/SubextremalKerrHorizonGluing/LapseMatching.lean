module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ConformalFields
public import TruthMines.Results.SubextremalKerrHorizonGluing.JunctionWidth

/-!
# Exact vacuum lapse matching on a common expanding optical collar

On a cylinder with prescribed strictly expanding radius and a fixed
round shape determinant, the positive vacuum lapse is uniquely fixed
by its value at one cut. This is the matching mechanism at each end
of the interpolated area trajectory.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

theorem expanding_lapse_unique {l u a : ℝ} (ha : a∈Ioo l u)
    {Ω Ω' φ L M N : Vec4 → ℝ}
    (hΩ : ContDiffOn ℝ 2 Ω (cylH4 l u))
    (hΩ' : ContDiffOn ℝ 2 Ω' (cylH4 l u))
    (hφ : ContDiffOn ℝ 3 φ (cylH4 l u))
    (hL : ContDiffOn ℝ 3 L (cylH4 l u))
    (hM : ContDiffOn ℝ 3 M (cylH4 l u))
    (hN : ContDiffOn ℝ 3 N (cylH4 l u))
    (hΩf : ∀ z∈cylH4 l u,Ω (projH4 z)=Ω z)
    (hΩ'f : ∀ z∈cylH4 l u,Ω' (projH4 z)=Ω' z)
    (hΩp : ∀ z∈cylH4 l u,0<Ω z) (hΩ'p : ∀ z∈cylH4 l u,0<Ω' z)
    (hφp : ∀ z∈cylH4 l u,0<φ z) (hvp : ∀ z∈cylH4 l u,0<pderiv4 1 φ z)
    (hLp : ∀ z∈cylH4 l u,0<L z)
    (hd : ∀ z∈cylH4 l u,0<L z*N z-(M z)^2)
    (hdt : ∀ z∈cylH4 l u,z 0=0 → N z*pderiv4 1 L z+L z*pderiv4 1 N z-2*M z*pderiv4 1 M z=0)
    (hR : ∀ z∈cylH4 l u,z 0=0 → ricci4 (jetDoubleNullMetric4
      (stage0JetData4 Ω (fun w=>φ w^2*L w) (fun w=>φ w^2*M w) (fun w=>φ w^2*N w))) z 1 1=0)
    (hR' : ∀ z∈cylH4 l u,z 0=0 → ricci4 (jetDoubleNullMetric4
      (stage0JetData4 Ω' (fun w=>φ w^2*L w) (fun w=>φ w^2*M w) (fun w=>φ w^2*N w))) z 1 1=0)
    (hcut : ∀ z∈cylH4 l u,z 0=0 → z 1=a → Ω z=Ω' z) :
    EqOn Ω Ω' (cylH4 l u) := by
  have he := raychaudhuriAlgebraicOmega0_eq_of_ricci_one_one_zero ha hΩ hφ hL hM hN
    hΩf hΩp hφp hvp hLp hd hdt hR
  have he' := raychaudhuriAlgebraicOmega0_eq_of_ricci_one_one_zero ha hΩ' hφ hL hM hN
    hΩ'f hΩ'p hφp hvp hLp hd hdt hR'
  intro z hz
  rw [← he z hz,← he' z hz]
  unfold raychaudhuriAlgebraicOmega0
  dsimp only
  have hw := initSlice4_mem_cylH4 ha (projH4_mem_cylH4.mpr hz)
  rw [hcut _ hw (by simp [initSlice4_eq_mkVec4]) (by simp [initSlice4_eq_mkVec4])]

namespace Collar

open Superposition Optics Polarization

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P Q : Patch} {s : ℕ}
    {Ω Ω' φ L M N f : Field X} {a : ℝ}

lemma OpticalPiece.restrict (h : OpticalPiece P s Ω L M N)
    (hc : P.chart=Q.chart) (hsub : Q.face⊆P.face) :
    OpticalPiece Q s Ω L M N := by
  have hr {F : Field X} (h : Order P s 0 F) : Order Q s 0 F :=
    Order.of_rep ((h.rep s (by omega)).restrictPatch hc hsub) le_rfl (by omega)
  exact ⟨⟨hr h.seed.lapse,hr h.seed.xx,hr h.seed.xy,hr h.seed.yy,
    h.seed.pos.restrictPatch hsub,h.seed.elliptic.restrictPatch hsub,h.seed.det.restrictPatch hsub⟩,
    h.lapseFixed,h.xxFixed,h.xyFixed,h.yyFixed,h.ray.mono fun x hx z hz=>hx z (hsub hz)⟩

lemma fixed_pos_on_cyl (hf : Fixed f) (hp : Lower P f) :
    ∀ᶠ x in 𝓝 0,∀ z∈cylH4 P.lo P.hi,0<f x z := by
  filter_upwards [near_iff.mp hp.pos] with x hx z hz
  rw [← hf x z]; exact hx _ (Patch.project hz)

lemma fixed_time_pos_on_cyl (hf : Fixed f) (hrep : Rep P s f)
    (hp : Lower P (partialField 1 f)) :
    ∀ᶠ x in 𝓝 0,∀ z∈cylH4 P.lo P.hi,0<pderiv4 1 (f x) z := by
  filter_upwards [hrep.smoothFixed (k:=1) (by omega) hf,near_iff.mp hp.pos] with x hx hp' z hz
  have hproj := (Patch.project (P:=P) hz).1
  have hdiff := (hx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hproj)).differentiableAt one_ne_zero
  have he := pderiv4_comp_projH4_ne_zero hdiff (by decide : (1:Fin 4)≠0)
  rw [show (fun z=>f x (projH4 z))=f x from funext (hf x)] at he
  rw [he]
  exact hp' _ (Patch.project hz)

theorem expanding_lapse_match (hs : 1≤s) (ha : a∈Ioo P.lo P.hi)
    (hΩ : Rep P s Ω) (hΩ' : Rep P s Ω') (hφ : Rep P s φ) (hL : Rep P s L)
    (hM : Rep P s M) (hN : Rep P s N)
    (hΩf : Fixed Ω) (hΩ'f : Fixed Ω') (hφf : Fixed φ) (hLf : Fixed L) (hMf : Fixed M) (hNf : Fixed N)
    (hΩp : Lower P Ω) (hΩ'p : Lower P Ω') (hφp : Lower P φ) (hvp : Lower P (partialField 1 φ))
    (hLp : Lower P L) (hd : Lower P (area L M N))
    (hdet : ∀ᶠ x in 𝓝 0,∀ z∈P.face,area L M N x z=(roundWeight4 z)^2)
    (hR : ∀ᶠ x in 𝓝 0,∀ z∈P.face,ricci4 (jetDoubleNullMetric4
      (stage0JetData4 (Ω x) (fun w=>φ x w^2*L x w) (fun w=>φ x w^2*M x w) (fun w=>φ x w^2*N x w))) z 1 1=0)
    (hR' : ∀ᶠ x in 𝓝 0,∀ z∈P.face,ricci4 (jetDoubleNullMetric4
      (stage0JetData4 (Ω' x) (fun w=>φ x w^2*L x w) (fun w=>φ x w^2*M x w) (fun w=>φ x w^2*N x w))) z 1 1=0)
    (hcut : ∀ᶠ x in 𝓝 0,∀ p,normSq2 p<4 → onCut (fun _=>a) Ω x p=onCut (fun _=>a) Ω' x p) :
    ∀ᶠ x in 𝓝 0,EqOn (Ω x) (Ω' x) (cylH4 P.lo P.hi) := by
  have hdf : Fixed (area L M N) := fun x z=>by simp [area,hLf x z,hMf x z,hNf x z]
  filter_upwards [hΩ.smoothFixed (k:=2) (by omega) hΩf,hΩ'.smoothFixed (k:=2) (by omega) hΩ'f,
    hφ.smoothFixed (k:=3) (by omega) hφf,hL.smoothFixed (k:=3) (by omega) hLf,
    hM.smoothFixed (k:=3) (by omega) hMf,hN.smoothFixed (k:=3) (by omega) hNf,
    fixed_pos_on_cyl hΩf hΩp,fixed_pos_on_cyl hΩ'f hΩ'p,fixed_pos_on_cyl hφf hφp,
    fixed_time_pos_on_cyl hφf hφ hvp,fixed_pos_on_cyl hLf hLp,fixed_pos_on_cyl hdf hd,
    roundDet_time hL hM hN hLf hMf hNf hdet,hR,hR',hcut] with x cΩ cΩ' cφ cL cM cN pΩ pΩ' pφ pv pL pd dt r r' hc
  exact expanding_lapse_unique ha cΩ cΩ' cφ cL cM cN (fun z _=>hΩf x z) (fun z _=>hΩ'f x z)
    pΩ pΩ' pφ pv pL pd (fun z hz hz0=>dt z ⟨hz,hz0⟩)
    (fun z hz hz0=>r z ⟨hz,hz0⟩) (fun z hz hz0=>r' z ⟨hz,hz0⟩)
    (fun z hz h0 h1=>by
      have he : mkVec4 0 a (z 2) (z 3)=z := by ext i; fin_cases i <;> simp [h0,h1]
      simpa [onCut,angle,he] using hc (angle z) hz.2)

end Collar
end TruthMines.SubextremalKerrHorizonGluing

