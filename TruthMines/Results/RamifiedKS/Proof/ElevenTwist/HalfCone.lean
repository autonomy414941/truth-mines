module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.LocalUnits

/-!
# The two lifted coordinates near an old order-two point

The action on the pair is interchange together with negation.
The sum coordinate is the central uniformizer times a unit.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Cover

variable {a b c : ℂ} {G U V W : ℂ → ℂ}

def markT (a : ℂ) (p : ℂ × ℂ) := a+p.1^2
def markH (a : ℂ) (p : ℂ × ℂ) := p.2 / markT a p
def localSign (a : ℂ) (U : ℂ → ℂ) (p : ℂ × ℂ) := p.1*U (markT a p)

def localFactor (a : ℂ) (U V W : ℂ → ℂ) (ε : ℂ) (p : ℂ × ℂ) :=
  let t := markT a p
  let h := markH a p
  lift t p.1 (ε*h) (U t) (V h) (W h)

@[simp] theorem markT_zero (a : ℂ) : markT a 0 = a := by simp [markT]
@[simp] theorem markH_zero (a : ℂ) : markH a 0 = 0 := by simp [markH]

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem markT_analytic (a : ℂ) : AnalyticAt ℂ (markT a) 0 := by unfold markT;fun_prop

theorem markH_analytic (ha : a ≠ 0) : AnalyticAt ℂ (markH a) 0 :=
  analyticAt_snd.div (markT_analytic a) (by rwa [markT_zero])

theorem local_analytic (ha : a ≠ 0) (h : Factors a b c G U V W) (ε : ℂ) :
    AnalyticAt ℂ (localFactor a U V W ε) 0 := by
  have ht := markT_analytic a
  have hh := markH_analytic ha
  have hu : AnalyticAt ℂ (fun p => U (markT a p)) 0 :=
    h.left.comp_of_eq ht (markT_zero a)
  have hv : AnalyticAt ℂ (fun p => V (markH a p)) 0 :=
    h.mid.comp_of_eq hh (markH_zero a)
  have hw : AnalyticAt ℂ (fun p => W (markH a p)) 0 :=
    h.right.comp_of_eq hh (markH_zero a)
  have he : AnalyticAt ℂ (fun p => ε * markH a p) 0 := analyticAt_const.mul hh
  exact ((analyticAt_fst.mul hv).add ((he.mul hu).mul hw)).div
    (analyticAt_const.sub (ht.mul (he.pow 2))) (by simp)

theorem local_deck (a : ℂ) (U V W : ℂ → ℂ) (ε s d : ℂ) :
    localFactor a U V W ε (-s,d) = -localFactor a U V W (-ε) (s,d) := by
  simp only [localFactor,markH,markT,neg_sq,neg_mul]
  exact finite_sign _ _ _ _ _ _

theorem local_central (h : Factors a b c G U V W) (ε s : ℂ) :
    localFactor a U V W ε (s,0) = s := by
  simp [localFactor,lift,markH,h.mid_one]

def LocalPair (a b c : ℂ) (G U V W : ℂ → ℂ) (p : ℂ × ℂ) : Prop :=
  let t := markT a p
  let z := localSign a U p
  let h := markH a p
  let l := localFactor a U V W 1 p
  let r := localFactor a U V W (-1) p
  z^2 = cub a b c t ∧ t ≠ 0 ∧ 1-t*h^2 ≠ 0 ∧
  value a b c t z h (G h) = a+l^2 ∧ value a b c t (-z) h (G h) = a+r^2 ∧
  V h ≠ 0 ∧ (l+r)/2 = p.1*V h/(1-t*h^2) ∧
    (l-r)/2 = h*U t*W h/(1-t*h^2)

theorem local_pair (ha : a ≠ 0) (h : Factors a b c G U V W) :
    ∀ᶠ p in 𝓝 0, LocalPair a b c G U V W p := by
  have h₁ := markT_analytic a
  have h₂ := markH_analytic ha
  have ht : Tendsto (markT a) (𝓝 0) (𝓝 a) := by simpa using h₁.continuousAt.tendsto
  have hh : Tendsto (markH a) (𝓝 0) (𝓝 0) := by simpa using h₂.continuousAt.tendsto
  have h₃ : ContinuousAt (fun p => 1-markT a p*markH a p^2) 0 :=
    continuousAt_const.sub (h₁.continuousAt.mul (h₂.continuousAt.pow 2))
  have hn : ∀ᶠ p in 𝓝 0, 1-markT a p*markH a p^2 ≠ 0 := h₃.eventually_ne (by simp)
  filter_upwards [ht.eventually h.left_sq,hh.eventually h.rule,hn,
    h₁.continuousAt.eventually_ne (by rwa [markT_zero] : markT a 0 ≠ 0),
    hh.eventually (h.mid.continuousAt.eventually_ne
      (by rw [h.mid_one];exact one_ne_zero : V 0 ≠ 0))] with p hu hvw hd ht' hne
  obtain ⟨hv,hw,hg⟩ := hvw
  have hs : p.1 ^ 2 = markT a p - a := by simp [markT]
  simp only [LocalPair,localSign,localFactor,one_mul,neg_one_mul,← hg]
  refine ⟨?_,ht',hd,?_,?_,hne,finite_sum _ _ _ _ _ _⟩
  · rw [mul_pow,hu,cub,← hs];ring
  · exact sub_eq_iff_eq_add'.mp (finite_square hs hu hv hw hd)
  · rw [flipped]
    exact sub_eq_iff_eq_add'.mp
      (finite_square (h:= -markH a p) hs hu (by rwa [neg_sq]) (by rwa [neg_sq]) (by rwa [neg_sq]))

end Cover

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
