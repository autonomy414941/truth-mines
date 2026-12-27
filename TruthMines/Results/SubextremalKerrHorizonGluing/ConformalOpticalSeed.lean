module

public import TruthMines.Results.SubextremalKerrHorizonGluing.UniformOpticalControl
public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseVariation

/-!
# Determinant-preserving free angular data

The nonlinear collar uses an arbitrary small additive perturbation of
the reference angular metric, with exact determinant normalization.
The differential of this normalization is the identity on the
trace-free directions. This realizes the actual shear directions used
by the endpoint operator, without adding an unwanted linear optical
radius variation.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

def conformalFactor (D l m n : ℝ) : ℝ := Real.sqrt (D/(l*n-m^2))

def normalizeAngular (D l m n : ℝ) (i : Fin 3) : ℝ :=
  conformalFactor D l m n * ![l,m,n] i

lemma normalizeAngular_det {D l m n : ℝ} (hD : 0<D) (h : 0<l*n-m^2) :
    normalizeAngular D l m n 0*normalizeAngular D l m n 2-
      normalizeAngular D l m n 1^2=D := by
  have hs : conformalFactor D l m n^2=D/(l*n-m^2) :=
    Real.sq_sqrt (div_nonneg hD.le h.le)
  calc
    _ = conformalFactor D l m n^2*(l*n-m^2) := by simp [normalizeAngular]; ring
    _ = _ := by rw [hs,div_mul_cancel₀ _ h.ne']

lemma normalizeAngular_pos {D l m n : ℝ} (hD : 0<D) (h : 0<l*n-m^2) (hl : 0<l) :
    0<normalizeAngular D l m n 0 := by
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hD h)) hl

lemma normalizeAngular_self {l m n : ℝ} (h : 0<l*n-m^2) (i : Fin 3) :
    normalizeAngular (l*n-m^2) l m n i=![l,m,n] i := by
  simp [normalizeAngular,conformalFactor,h.ne']

/-- Exact differential of the determinant-normalizing map on a
trace-free tangent vector at a positive definite matrix. -/
theorem normalizeAngular_deriv_of_tracefree {l m n : ℝ→ℝ} {u v w : ℝ}
    (hl : HasDerivAt l u 0) (hm : HasDerivAt m v 0) (hn : HasDerivAt n w 0)
    (hdet : 0<l 0*n 0-m 0^2)
    (htr : n 0*u + l 0*w-2*m 0*v=0) (i : Fin 3) :
    HasDerivAt (fun t=>normalizeAngular (l 0*n 0-m 0^2) (l t) (m t) (n t) i)
      (![u,v,w] i) 0 := by
  let D := l 0*n 0-m 0^2
  have hd : HasDerivAt (fun t=>l t*n t-m t^2) 0 0 := by
    convert (hl.mul hn).sub (hm.pow 2) using 1 <;> ring_nf
    linarith only [htr]
  have hq : HasDerivAt (fun t=>D/(l t*n t-m t^2)) 0 0 := by
    convert (hasDerivAt_const (0:ℝ) D).div hd hdet.ne' using 1 <;> ring
  have hq₀ : D/(l 0*n 0-m 0^2)=1 := div_self hdet.ne'
  have hs : HasDerivAt (fun t=>conformalFactor D (l t) (m t) (n t)) 0 0 := by
    have hh := hq.sqrt (by rw [hq₀]; norm_num)
    convert hh using 1 <;> simp [conformalFactor,D,hq₀]
  have hs₀ : conformalFactor D (l 0) (m 0) (n 0)=1 := by
    rw [conformalFactor,hq₀,Real.sqrt_one]
  fin_cases i
  · simpa [normalizeAngular,hs₀,D] using hs.fun_mul hl
  · simpa [normalizeAngular,hs₀,D] using hs.fun_mul hm
  · simpa [normalizeAngular,hs₀,D] using hs.fun_mul hn

end TruthMines.SubextremalKerrHorizonGluing.Optics

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open TruthMines.BlackHoleUniqueness
open Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s : ℕ} {D L M N Ω : Field X}

def normalizedAngular (D L M N : Field X) (i : Fin 3) : Field X :=
  fun x z=>normalizeAngular (D x z) (L x z) (M x z) (N x z) i

lemma normalizedAngular_rep (hD : Rep P s D) (hL : Rep P s L) (hM : Rep P s M)
    (hN : Rep P s N) (hDp : Lower P D) (hp : Lower P (area L M N))
    (i : Fin 3) : Rep P s (normalizedAngular D L M N i) := by
  have hd := (hL.mul hN).sub hM.squared
  have hf' : Rep P s (fun x z=>Real.sqrt (D x z/(area L M N x z))) := by
    have hnum := hD.sqrt hDp
    have hden := hd.sqrt hp
    have hdenp : Lower P (fun x z=>Real.sqrt (area L M N x z)) := by
      obtain ⟨d,hd,h⟩ := hp
      exact ⟨Real.sqrt d,Real.sqrt_pos.mpr hd,h.mono fun q hq=>Real.sqrt_le_sqrt hq⟩
    apply (hnum.div hden hdenp).congr
    filter_upwards [hDp.pos,hp.pos] with q hq hq'
    exact (Real.sqrt_div hq.le _).symm
  fin_cases i
  · exact hf'.mul hL
  · exact hf'.mul hM
  · exact hf'.mul hN

/-- The free conformal metric can be normalized on one complete
cylinder in the actual angular Sobolev space. The base margin and
determinant identity ensure uniform positivity of the resulting seed. -/
theorem normalizedAngular_seed (hP : P.lo<P.hi)
    (hΩ : Rep P s Ω) (hΩp : Lower P Ω)
    (hD : Rep P s D) (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hDp : Lower P D) (hp : Lower P (area L M N))
    {d : ℝ} (hd : 0<d)
    (hbase : ∀ z∈P.face, D 0 z=area L M N 0 z)
    (hLbase : ∀ z∈P.face,2*d≤L 0 z) :
    Seed P s Ω (normalizedAngular D L M N 0) (normalizedAngular D L M N 1)
      (normalizedAngular D L M N 2) := by
  have h₀ := normalizedAngular_rep hD hL hM hN hDp hp 0
  have h₁ := normalizedAngular_rep hD hL hM hN hDp hp 1
  have h₂ := normalizedAngular_rep hD hL hM hN hDp hp 2
  have hdet : ∀ᶠ q in P.near X,area (normalizedAngular D L M N 0)
      (normalizedAngular D L M N 1) (normalizedAngular D L M N 2) q.1 q.2=D q.1 q.2 := by
    filter_upwards [hDp.pos,hp.pos] with q hq hq'
    exact normalizeAngular_det hq hq'
  have hl : Lower P (normalizedAngular D L M N 0) := by
    apply h₀.lower_of_base hP hd
    intro z hz
    have hp' : 0<L 0 z*N 0 z-(M 0 z)^2 := (near_iff.mp hp.pos).self_of_nhds z hz
    rw [normalizedAngular,hbase z hz]
    change 2*d≤normalizeAngular (L 0 z*N 0 z-(M 0 z)^2) (L 0 z) (M 0 z) (N 0 z) 0
    rw [normalizeAngular_self hp']
    exact hLbase z hz
  exact ⟨Order.of_rep hΩ le_rfl (by omega),Order.of_rep h₀ le_rfl (by omega),
    Order.of_rep h₁ le_rfl (by omega),Order.of_rep h₂ le_rfl (by omega),
    hΩp,hl,hDp.congr (hdet.mono fun q hq=>hq.symm)⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar
