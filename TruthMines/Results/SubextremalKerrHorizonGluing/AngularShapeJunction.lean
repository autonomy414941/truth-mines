module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricAreaJunction

/-!
# Arbitrary positive angular shape interpolation

Positive definite angular metrics are interpolated before their
determinants are normalized. In particular no smallness of the
difference between the initial and final angular shapes is needed.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

theorem angularCross_pos {l m n L M N : ℝ} (hl : 0<l) (hL : 0<L)
    (hd : 0<l*n-m^2) (hD : 0<L*N-M^2) :
    0<l*N+L*n-2*m*M := by
  have h : l*L*(l*N+L*n-2*m*M)=
      l^2*(L*N-M^2)+L^2*(l*n-m^2)+(l*M-L*m)^2 := by ring
  have hp : 0<l^2*(L*N-M^2)+L^2*(l*n-m^2)+(l*M-L*m)^2 := by positivity
  rw [← h] at hp
  exact (pos_of_mul_pos_right hp (mul_pos hl hL).le)

theorem angularBlend_det_lower {l m n L M N t d : ℝ}
    (hl : 0<l) (hL : 0<L) (hd : 0<d)
    (hlD : d≤l*n-m^2) (hLD : d≤L*N-M^2)
    (ht : 0≤t) (ht' : t≤1) :
    d/2≤(t*l+(1-t)*L)*(t*n+(1-t)*N)-(t*m+(1-t)*M)^2 := by
  have hCross := angularCross_pos hl hL (hd.trans_le hlD) (hd.trans_le hLD)
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) hCross.le
  have h₁ := mul_le_mul_of_nonneg_left hlD (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left hLD (sq_nonneg (1-t))
  have h₃ := mul_nonneg hd.le (sq_nonneg (t-1/2))
  nlinarith only [h,h₁,h₂,h₃]

def angularRadius (D l m n : ℝ) : ℝ := Real.sqrt (Real.sqrt ((l*n-m^2)/D))

lemma angularRadius_pos {D l m n : ℝ} (hD : 0<D) (hd : 0<l*n-m^2) :
    0<angularRadius D l m n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hd hD))

theorem angularRadius_reconstruct {D l m n : ℝ} (hD : 0<D) (hd : 0<l*n-m^2) (i : Fin 3) :
    (angularRadius D l m n)^2*normalizeAngular D l m n i=![l,m,n] i := by
  have h : (angularRadius D l m n)^2=Real.sqrt ((l*n-m^2)/D) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs : Real.sqrt ((l*n-m^2)/D)*conformalFactor D l m n=1 := by
    rw [conformalFactor,← Real.sqrt_mul (div_nonneg hd.le hD.le),
      show (l*n-m^2)/D*(D/(l*n-m^2))=1 by field_simp [hD.ne',hd.ne'],Real.sqrt_one]
  rw [h,normalizeAngular,← mul_assoc,hs,one_mul]

end TruthMines.SubextremalKerrHorizonGluing.Optics

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Optics Superposition Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : Patch} {s : ℕ} {D L M N l m n : Field X}

def blendAngular (χ : ℝ→ℝ) (A B : Field X) : Field X :=
  fun x z=>χ (z 1)*A x z+(1-χ (z 1))*B x z

lemma blendAngular_rep {χ : ℝ→ℝ} (hχ : ContDiff ℝ ∞ χ)
    {A B : Field X} (hA : Rep P s A) (hB : Rep P s B) :
    Rep P s (blendAngular χ A B) :=
  ((Rep.scalar (a:=fun q:X×ℝ=>χ q.2) (hχ.comp contDiff_snd)).mul hA).add
    ((Rep.scalar (a:=fun q:X×ℝ=>1-χ q.2) ((contDiff_const.sub hχ).comp contDiff_snd)).mul hB)

lemma blendAngular_fixed {χ : ℝ→ℝ} {A B : Field X} (hA : Fixed A) (hB : Fixed B) :
    Fixed (blendAngular χ A B) := fun x z=>by simp [blendAngular,hA x z,hB x z]

lemma blendAngular_lower {χ : ℝ→ℝ} (hχ : ∀ t,0≤χ t ∧ χ t≤1)
    (hl : Lower P l) (hL : Lower P L) :
    Lower P (blendAngular χ l L) := by
  obtain ⟨d,hd,hd'⟩ := hl
  obtain ⟨e,he,he'⟩ := hL
  let a := min d e
  refine ⟨a,lt_min hd he,?_⟩
  filter_upwards [hd',he'] with q hq hq'
  have ht := hχ (q.2 1)
  have h1 := mul_le_mul_of_nonneg_left ((min_le_left d e).trans hq) ht.1
  have h2 := mul_le_mul_of_nonneg_left ((min_le_right d e).trans hq') (sub_nonneg.mpr ht.2)
  unfold blendAngular
  linarith [show χ (q.2 1)*a+(1-χ (q.2 1))*a=a by ring]

lemma blendAngular_det_lower {χ : ℝ→ℝ} (hχ : ∀ t,0≤χ t ∧ χ t≤1)
    (hl : Lower P l) (hL : Lower P L)
    (hd : Lower P (area l m n)) (hD : Lower P (area L M N)) :
    Lower P (area (blendAngular χ l L) (blendAngular χ m M) (blendAngular χ n N)) := by
  obtain ⟨d,hdp,hd'⟩ := hd
  obtain ⟨e,hep,he'⟩ := hD
  refine ⟨min d e/2,div_pos (lt_min hdp hep) (by norm_num),?_⟩
  filter_upwards [hl.pos,hL.pos,hd',he'] with q hql hqL hqd hqD
  exact angularBlend_det_lower hql hqL (lt_min hdp hep)
    ((min_le_left d e).trans hqd) ((min_le_right d e).trans hqD)
    (hχ _).1 (hχ _).2

lemma angularRadius_field_rep (hD : Rep P s D) (hL : Rep P s L) (hM : Rep P s M) (hN : Rep P s N)
    (hDp : Lower P D) (hp : Lower P (area L M N)) (hP : P.lo<P.hi) :
    Rep P s (fun x z=>angularRadius (D x z) (L x z) (M x z) (N x z)) ∧
    Lower P (fun x z=>angularRadius (D x z) (L x z) (M x z) (N x z)) := by
  let f : Field X := fun x z=>area L M N x z/D x z
  have h : Rep P s f := ((hL.mul hN).sub hM.squared).div hD hDp
  obtain ⟨d,hd,hd'⟩ := hp
  obtain ⟨B,hB,hB'⟩ := hD.uniform_abs hP
  have hB'' : ∀ᶠ q in P.near X,|D q.1 q.2|≤B := near_iff.mpr hB'
  have hf : Lower P f := by
    refine ⟨d/B,div_pos hd hB,?_⟩
    filter_upwards [hd',hB'',hDp.pos] with q hq hq' hq''
    exact (div_le_div_of_nonneg_left hd.le hq'' ((le_abs_self _).trans hq')).trans
      (div_le_div_of_nonneg_right hq hq''.le)
  obtain ⟨a,ha,ha'⟩ := hf
  have hroot : Lower P (fun x z=>Real.sqrt (f x z)) :=
    ⟨Real.sqrt a,Real.sqrt_pos.mpr ha,ha'.mono fun q hq=>Real.sqrt_le_sqrt hq⟩
  have hroot2 : Lower P (fun x z=>Real.sqrt (Real.sqrt (f x z))) :=
    ⟨Real.sqrt (Real.sqrt a),Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha),
      ha'.mono fun q hq=>Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hq)⟩
  exact ⟨(h.sqrt ⟨a,ha,ha'⟩).sqrt hroot,hroot2⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar
