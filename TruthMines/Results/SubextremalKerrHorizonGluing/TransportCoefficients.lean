module

public import TruthMines.Results.SubextremalKerrHorizonGluing.JetOperations

/-!
# Regularity of the Ricci and transport coefficients
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

/-! ## Ricci losses by tensor contraction, without coordinate expansion -/

section CurvatureBudget

structure Tensor (P : Patch) (s n : ℕ) (G : X → Sym2Field4) : Prop where
  metric : ∀ i j : Fin 4, Budget P s n (wt i + wt j - 2) (fun x z => G x z i j)
  cometric : ∀ i j : Fin 4, Budget P s n (2 - wt i - wt j) (fun x z => (G x z)⁻¹ i j)

variable {G : X → Sym2Field4}

lemma Budget.as_weight (hf : Budget P s n a f) (h : a = b) : Budget P s n b f :=
  h ▸ hf

lemma Tensor.christoffel (h : Tensor P s (n+1) G) (l i j : Fin 4) :
    Budget P s n (wt i + wt j - wt l) (fun x z => christoffel4 (G x) z l i j) := by
  unfold christoffel4
  apply Budget.scale
  apply Budget.sum
  intro k
  have h₁ := (h.metric j k).derive i
  have h₂ := ((h.metric i k).derive j).as_weight
    (b := wt j + wt k - 2 + wt i) (by omega)
  have h₃ := ((h.metric i j).derive k).as_weight
    (b := wt j + wt k - 2 + wt i) (by omega)
  exact (h.cometric l k).truncate.mul_as ((h₁.add h₂).sub h₃) (by omega)

lemma Tensor.riemann (h : Tensor P s (n+2) G) (l k i j : Fin 4) :
    Budget P s n (wt k + wt i + wt j - wt l) (fun x z => riemann4 (G x) z l k i j) := by
  have hd₁ := ((h.christoffel l j k).derive i).as_weight
    (b := wt k + wt i + wt j - wt l) (by omega)
  have hd₂ := ((h.christoffel l i k).derive j).as_weight
    (b := wt k + wt i + wt j - wt l) (by omega)
  unfold riemann4
  refine (hd₁.sub hd₂).add ?_
  apply Budget.sum
  intro p
  exact ((h.christoffel l i p).truncate.mul_as (h.christoffel p j k).truncate
    (b := wt j + wt k - wt p) (c := wt k + wt i + wt j - wt l) (by omega)).sub
    ((h.christoffel l j p).truncate.mul_as (h.christoffel p i k).truncate (by omega))

theorem Tensor.ricci (h : Tensor P s (n+2) G) (i j : Fin 4) :
    Budget P s n (wt i + wt j) (fun x z => ricci4 (G x) z i j) := by
  unfold ricci4
  apply Budget.sum
  intro l
  exact (h.riemann l i l j).as_weight (by omega)

end CurvatureBudget

/-! ## Extending a trace by constancy in the normal direction -/

section JetProjection

def RegularTrace (P : Patch) (n : ℕ) (f : Field X) :=
  ∀ᶠ x in 𝓝 (0 : X), ContDiffOn ℝ (n : WithTop ℕ∞) (f x) (cylH4 P.lo P.hi) ∧
    ∀ z ∈ cylH4 P.lo P.hi, f x (projH4 z) = f x z

omit [NormedSpace ℝ X] in
lemma RegularTrace.regular (h : RegularTrace P (n+1) f) : Regular P f := by
  apply near_iff.mpr
  filter_upwards [h] with x hx
  intro z hz
  filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz.1] with w hw
  exact (hx.1.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt (by simp)

omit [NormedSpace ℝ X] in
lemma RegularTrace.project (h : RegularTrace P (n+1) f) (i : Fin 4) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ z ∈ cylH4 P.lo P.hi,
      pderiv4 i (f x) z = pderiv4 i (fun w => f x (projH4 w)) z := by
  filter_upwards [h] with x hx
  intro z hz
  have he : f x =ᶠ[𝓝 z] fun w => f x (projH4 w) := by
    filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz] with w hw using (hx.2 w hw).symm
  unfold pderiv4
  rw [he.fderiv_eq]

omit [NormedSpace ℝ X] in
lemma RegularTrace.normal (h : RegularTrace P (n+1) f) :
    GermEq P (fun _ _ => 0) (partialField 0 f) := by
  apply near_iff.mpr
  filter_upwards [h.project 0] with x hx
  intro z hz
  filter_upwards [(isOpen_cylH4 _ _).mem_nhds hz.1] with w hw
  exact ((hx w hw).trans (pderiv4_comp_projH4_zero _ w)).symm

omit [NormedSpace ℝ X] in
lemma RegularTrace.tangent (h : RegularTrace P (n+1) f) {i : Fin 4} (hi : i ≠ 0) :
    RegularTrace P n (partialField i f) := by
  filter_upwards [h,h.project i] with x hx he
  refine ⟨contDiffOn_pderiv4_of_open n i (isOpen_cylH4 _ _) hx.1,?_⟩
  intro z hz
  have hz' := (projH4_mem_cylH4 (z := z)).mpr hz
  exact ((he z hz).trans (pderiv4_comp_projH4_ne_zero
    ((hx.1.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz')).differentiableAt (by simp)) hi)).symm

lemma Order.budget (hf : Order P s a f) (hr : RegularTrace P n f) :
    Budget P s n a f := by
  induction n generalizing a f with
  | zero => exact hf
  | succ n ih =>
    refine Budget.mk hf hr.regular fun i => ?_
    by_cases hi : i = 0
    · subst i
      exact Budget.zero.congr hr.normal
    exact ih (hf.tangent hr.regular.diff hi) (hr.tangent hi)

lemma Order.extend (hf : Order P s a f) (hs : a + n ≤ (s : ℤ)) :
    Budget P s n a (fun x z => f x (projH4 z)) := by
  apply hf.proj.budget
  have h := (hf.rep n (by omega)).smooth (k := n) (by omega)
  filter_upwards [h] with x hx
  exact ⟨hx,fun z _ => by simp⟩

end JetProjection

/-! ## The double-null metric and its inverse in the jet filtration -/

section GaugeBudget

/-- Uniform nondegeneracy is needed only on the initial face. -/
structure Gauge (P : Patch) (s n : ℕ) (Ω B C L M N : Field X) : Prop where
  lapse : Budget P s n 0 Ω
  shiftX : Budget P s n (-1) B
  shiftY : Budget P s n (-1) C
  xx : Budget P s n 0 L
  xy : Budget P s n 0 M
  yy : Budget P s n 0 N
  pos : Lower P Ω
  det : Lower P (fun x z => L x z * N x z - M x z ^ 2)

variable {Ω B C L M N : Field X}

namespace Gauge

lemma metric (h : Gauge P s n Ω B C L M N) (i j : Fin 4) :
    Budget P s n (wt i + wt j - 2)
      (fun x z => doubleNullMetric4 (Ω x) (B x) (C x) (L x) (M x) (N x) z i j) := by
  have hv := h.lapse.square.scale (-2)
  have hx := ((h.xx.mul h.shiftX).add (h.xy.mul h.shiftY)).neg
  have hy := ((h.xy.mul h.shiftX).add (h.yy.mul h.shiftY)).neg
  have ht := ((h.xx.mul (h.shiftX.pow 2)).add
    (((h.xy.scale 2).mul h.shiftX).mul h.shiftY)).add (h.yy.mul (h.shiftY.pow 2))
  fin_cases i <;> fin_cases j
  · exact Budget.zero
  · exact hv
  · exact Budget.zero
  · exact Budget.zero
  · exact hv
  · exact ht
  · exact hx
  · exact hy
  · exact Budget.zero
  · exact hx
  · exact h.xx
  · exact h.xy
  · exact Budget.zero
  · exact hy
  · exact h.xy
  · exact h.yy

lemma inverse (h : Gauge P s n Ω B C L M N) (i j : Fin 4) :
    Budget P s n (2 - wt i - wt j)
      (fun x z => doubleNullInvMat4 (Ω x) (B x) (C x) (L x) (M x) (N x) z i j) := by
  have hd : Budget P s n 0 (fun x z => L x z * N x z - M x z ^ 2) :=
    (h.xx.mul h.yy).sub h.xy.square
  have hv := ((Budget.const 1).div (h.lapse.square.scale 2)
    ((Lower.const (by norm_num : (0:ℝ) < 2)).mul h.pos.sq)).neg
  have hx := hv.mul h.shiftX
  have hy := hv.mul h.shiftY
  have hm := h.xy.neg.div hd h.det
  fin_cases i <;> fin_cases j
  · exact Budget.zero
  · exact hv
  · exact hx
  · exact hy
  · exact hv
  · exact Budget.zero
  · exact Budget.zero
  · exact Budget.zero
  · exact hx
  · exact Budget.zero
  · exact h.yy.div hd h.det
  · exact hm
  · exact hy
  · exact Budget.zero
  · exact hm
  · exact h.xx.div hd h.det

theorem tensor (h : Gauge P s (n+1) Ω B C L M N) :
    Tensor P s (n+1)
      (fun x => doubleNullMetric4 (Ω x) (B x) (C x) (L x) (M x) (N x)) := by
  refine ⟨h.metric,fun i j => (h.inverse i j).congr ?_⟩
  have hd : Budget P s (n+1) 0 (fun x z => L x z * N x z - M x z ^ 2) :=
    (h.xx.mul h.yy).sub h.xy.square
  filter_upwards [h.lapse.regular.diff,hd.regular.diff,h.pos.pos,h.det.pos] with q hΩ hD p d
  filter_upwards [hΩ.continuousAt.eventually_ne p.ne',hD.continuousAt.eventually_ne d.ne']
    with z h₁ h₂
  rw [inv_doubleNullMetric4 h₁ h₂]

end Gauge

end GaugeBudget

/-! ## Nonlinear Ricci traces from the nineteen scalar null jets -/

section JetProfile

variable {J : X → DoubleNullJetData4}

structure Seed (P : Patch) (s : ℕ) (Ω L M N : Field X) : Prop where
  lapse : Order P s 0 Ω
  xx : Order P s 0 L
  xy : Order P s 0 M
  yy : Order P s 0 N
  pos : Lower P Ω
  elliptic : Lower P L
  det : Lower P (fun x z => L x z * N x z - M x z ^ 2)

structure Profile (P : Patch) (s : ℕ) (J : X → DoubleNullJetData4) : Prop where
  seed : Seed P s (fun x => (J x).Ω₀) (fun x => (J x).g22)
    (fun x => (J x).g23) (fun x => (J x).g33)
  b12 : Order P s 1 (fun x => (J x).b12)
  b13 : Order P s 1 (fun x => (J x).b13)
  k22 : Order P s 2 (fun x => (J x).k22)
  k23 : Order P s 2 (fun x => (J x).k23)
  k33 : Order P s 2 (fun x => (J x).k33)
  w1 : Order P s 2 (fun x => (J x).w1)
  b22 : Order P s 3 (fun x => (J x).b22)
  b23 : Order P s 3 (fun x => (J x).b23)
  h22 : Order P s 4 (fun x => (J x).h22)
  h23 : Order P s 4 (fun x => (J x).h23)
  h33 : Order P s 4 (fun x => (J x).h33)
  w2 : Order P s 4 (fun x => (J x).w2)
  b32 : Order P s 5 (fun x => (J x).b32)
  b33 : Order P s 5 (fun x => (J x).b33)
  tau3 : Order P s 6 (fun x => (J x).tau3)

omit [NormedSpace ℝ X] in
lemma Lower.congr (hf : Lower P f) (h : ∀ᶠ q in P.near X, f q.1 q.2 = g q.1 q.2) :
    Lower P g := by
  obtain ⟨d,hd,hf⟩ := hf
  exact ⟨d,hd,(hf.and h).mono fun _ hq => hq.1.trans_eq hq.2⟩

namespace Profile

variable (hs : 9 ≤ s)
include hs

lemma omega {w u : Field X} (hf : Order P s 0 f) (hw : Order P s 2 w)
    (hu : Order P s 4 u) :
    Budget P s 3 0 (fun x z => f x (projH4 z) * Real.exp
      (z 0 * w x (projH4 z) + 1 / 2 * (z 0)^2 * u x (projH4 z))) := by
  have t : Budget P s 3 (-2) (fun (_ : X) z => z 0) := Budget.normal
  have h₁ := t.mul_as (hw.extend (n := 3) (by omega)) (c := 0) (by omega)
  have h₂ := ((t.pow 2).scale (1/2)).mul_as (hu.extend (n := 3) (by omega))
    (c := 0) (by norm_num)
  exact (hf.extend (n := 3) (by omega)).mul_as (h₁.add h₂).exp (by omega)

lemma beta {u v w : Field X} (hu : Order P s 1 u) (hv : Order P s 3 v)
    (hw : Order P s 5 w) :
    Budget P s 3 (-1) (fun x z =>
      z 0 * u x (projH4 z) + 1 / 2 * (z 0)^2 * v x (projH4 z) +
        1 / 6 * (z 0)^3 * w x (projH4 z)) := by
  have t : Budget P s 3 (-2) (fun (_ : X) z => z 0) := Budget.normal
  exact ((t.mul_as (hu.extend (by omega)) (c := -1) (by omega)).add
    (((t.pow 2).scale (1/2)).mul_as (hv.extend (by omega)) (by norm_num))).add
    (((t.pow 3).scale (1/6)).mul_as (hw.extend (by omega)) (by norm_num))

lemma gamma {u v w : Field X} (hf : Order P s 0 f) (hu : Order P s 2 u)
    (hv : Order P s 4 v) (hw : Order P s 6 w) :
    Budget P s 3 0 (fun x z =>
      f x (projH4 z) + z 0 * u x (projH4 z) + 1 / 2 * (z 0)^2 * v x (projH4 z) +
      1 / 12 * (z 0)^3 * w x (projH4 z) * f x (projH4 z)) := by
  have t : Budget P s 3 (-2) (fun (_ : X) z => z 0) := Budget.normal
  have p := hf.extend (n := 3) (by omega)
  have v₁ := t.mul_as (hu.extend (by omega)) (c := 0) (by omega)
  have v₂ := ((t.pow 2).scale (1/2)).mul_as (hv.extend (by omega)) (c := 0) (by norm_num)
  have v₃ := ((t.pow 3).scale (1/12)).mul_as (hw.extend (by omega)) (c := 0) (by norm_num)
  exact ((p.add v₁).add v₂).add (v₃.mul_as p (by norm_num))

theorem gauge (h : Profile P s J) :
    Gauge P s 3 (fun x => jetOmega4 (J x)) (fun x => jetBeta2 (J x))
      (fun x => jetBeta3 (J x)) (fun x => jetGamma22 (J x))
      (fun x => jetGamma23 (J x)) (fun x => jetGamma33 (J x)) := by
  refine ⟨omega hs h.seed.lapse h.w1 h.w2, beta hs h.b12 h.b22 h.b32,
    beta hs h.b13 h.b23 h.b33, gamma hs h.seed.xx h.k22 h.h22 h.tau3,
    gamma hs h.seed.xy h.k23 h.h23 h.tau3, gamma hs h.seed.yy h.k33 h.h33 h.tau3,?_,?_⟩
  · apply h.seed.pos.congr
    filter_upwards [near_face] with q hq
    simp [jetOmega4,hq.2,projH4_eq_self hq.2]
  · apply h.seed.det.congr
    filter_upwards [near_face] with q hq
    simp [jetGamma22,jetGamma23,jetGamma33,hq.2,projH4_eq_self hq.2]

theorem ricci (h : Profile P s J) (i j : Fin 4) :
    Order P s (wt i + wt j) (fun x z => ricci4 (jetDoubleNullMetric4 (J x)) (projH4 z) i j) :=
  (((h.gauge hs).tensor.ricci (n := 1) i j).order).proj

theorem incoming (h : Profile P s J) (i j : Fin 4) :
    Order P s (wt i + wt j + 2)
      (fun x z => pderiv4 0 (fun w => ricci4 (jetDoubleNullMetric4 (J x)) w i j) (projH4 z)) :=
  ((((h.gauge hs).tensor.ricci (n := 1) i j).derive 0).order).proj

end Profile

end JetProfile

/-! ## The angular coefficient field for the vacuum transport hierarchy -/

variable {Ω L M N : Field X}

def area (L M N : Field X) : Field X := fun x z => L x z * N x z - M x z ^ 2

lemma Rep.squared (hf : Rep P s f) : Rep P s (fun x z => f x z ^ 2) := hf.pow 2

lemma Rep.scale (hf : Rep P s f) (c : ℝ) : Rep P s (fun x z => c * f x z) :=
  (Rep.const c).mul hf

omit [NormedSpace ℝ X] in
lemma Lower.scale (hf : Lower P f) {c : ℝ} (hc : 0 < c) :
    Lower P (fun x z => c * f x z) := (Lower.const hc).mul hf

structure Coeff (P : Patch) (s : ℕ) (Ω L M N : Field X) : Prop where
  lapse : Rep P s Ω
  xx : Rep P s L
  xy : Rep P s M
  yy : Rep P s N
  dlapse : Rep P s (partialField 1 Ω)
  dxx : Rep P s (partialField 1 L)
  dxy : Rep P s (partialField 1 M)
  dyy : Rep P s (partialField 1 N)
  pos : Lower P Ω
  elliptic : Lower P L
  det : Lower P (area L M N)

namespace Coeff

lemma determinant (h : Coeff P s Ω L M N) : Rep P s (area L M N) :=
  (h.xx.mul h.yy).sub h.xy.squared

lemma drift (h : Coeff P s Ω L M N) :
    Rep P s (fun x => stage1Drift4 (Ω x) (L x) (M x) (N x)) := by
  have d := ((h.yy.mul h.dxx).add (h.xx.mul h.dyy)).sub ((h.xy.scale 2).mul h.dxy)
  exact (((h.dlapse.scale 2).div h.lapse h.pos).sub
    (d.div (h.determinant.scale 2) (h.det.scale (by norm_num)))).proj

lemma lower (h : Coeff P s Ω L M N) (hr : r ≤ s) : Coeff P r Ω L M N :=
  ⟨h.lapse.lower hr,h.xx.lower hr,h.xy.lower hr,h.yy.lower hr,
    h.dlapse.lower hr,h.dxx.lower hr,h.dxy.lower hr,h.dyy.lower hr,
    h.pos,h.elliptic,h.det⟩

lemma seed (h : Coeff P s Ω L M N) : Seed P s Ω L M N :=
  ⟨Order.of_rep h.lapse le_rfl (by omega),Order.of_rep h.xx le_rfl (by omega),
   Order.of_rep h.xy le_rfl (by omega),Order.of_rep h.yy le_rfl (by omega),
   h.pos,h.elliptic,h.det⟩

lemma kMatrix (h : Coeff P s Ω L M N) (i j : Fin 3) :
    Rep P s (fun x => stage2ODE_Mat4 (L x) (M x) (N x) i j) := by
  have aux {a : Field X} (ha : Rep P s a) :=
    (ha.neg.div (h.determinant.scale 4) (h.det.scale (by norm_num))).proj
  fin_cases i <;> fin_cases j
  · exact aux (((h.xx.mul h.dyy).add ((h.xy.scale 2).mul h.dxy)).sub ((h.yy.scale 2).mul h.dxx))
  · exact aux (((h.xx.scale (-4)).mul h.dxy).add ((h.xy.scale 2).mul h.dxx))
  · exact aux (h.xx.mul h.dxx)
  · exact aux (((h.xy.scale 2).mul h.dyy).sub (h.yy.mul h.dxy))
  · exact aux ((h.xx.neg.mul h.dyy).sub (h.yy.mul h.dxx))
  · exact aux ((h.xx.neg.mul h.dxy).add ((h.xy.scale 2).mul h.dxx))
  · exact aux (h.yy.mul h.dyy)
  · exact aux (((h.xy.scale 2).mul h.dyy).sub ((h.yy.scale 4).mul h.dxy))
  · exact aux ((((h.xx.scale (-2)).mul h.dyy).add ((h.xy.scale 2).mul h.dxy)).add
      (h.yy.mul h.dxx))

lemma hMatrix (h : Coeff P s Ω L M N) (i j : Fin 2) :
    Rep P s (fun x => stage5ODE_Mat4 (L x) (M x) (N x) i j) := by
  have aux {a : Field X} (ha : Rep P s a) :=
    (ha.neg.div (h.determinant.scale 4) (h.det.scale (by norm_num))).proj
  fin_cases i <;> fin_cases j
  · exact aux (((h.xx.mul h.dyy).add ((h.xy.scale 2).mul h.dxy)).sub ((h.yy.scale 3).mul h.dxx))
  · exact aux (((h.xx.scale (-4)).mul h.dxy).add ((h.xy.scale 4).mul h.dxx))
  · exact aux (((h.xy.scale 2).mul h.dyy).sub
      ((((h.xy.scale 2).mul h.yy).mul h.dxx).div h.xx h.elliptic))
  · exact aux ((((h.xx.neg.mul h.dyy).sub ((h.xy.scale 2).mul h.dxy)).sub (h.yy.mul h.dxx)).add
      (((h.xy.squared.scale 4).mul h.dxx).div h.xx h.elliptic))

end Coeff

lemma Rep.timeProj (hf : Rep P s f) :
    Rep P s (partialField 1 (fun x z => f x (projH4 z))) := by
  apply hf.proj.time
  apply near_iff.mpr
  filter_upwards [hf.smooth (k := 1) (by omega)] with x hx
  intro z hz
  exact (hx.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hz.1)).differentiableAt (by simp)

lemma Seed.projected (h : Seed P s Ω L M N) :
    Coeff P s (fun x z => Ω x (projH4 z)) (fun x z => L x (projH4 z))
      (fun x z => M x (projH4 z)) (fun x z => N x (projH4 z)) := by
  have h₁ := h.lapse.rep s (by omega)
  have h₂ := h.xx.rep s (by omega)
  have h₃ := h.xy.rep s (by omega)
  have h₄ := h.yy.rep s (by omega)
  refine ⟨h₁.proj,h₂.proj,h₃.proj,h₄.proj,h₁.timeProj,h₂.timeProj,h₃.timeProj,h₄.timeProj,
    h.pos.congr ?_,h.elliptic.congr ?_,h.det.congr ?_⟩
  all_goals
    filter_upwards [near_face] with q hq
    simp only [area,projH4_eq_self hq.2]

end TruthMines.SubextremalKerrHorizonGluing.Collar
