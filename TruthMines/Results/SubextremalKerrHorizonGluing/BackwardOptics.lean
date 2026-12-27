module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RaychaudhuriControl
public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarPropagator
public import TruthMines.Results.SubextremalKerrHorizonGluing.TransportCoefficients

/-!
# Backward optical control on a non-expanding terminal collar

The algebraic lapse solver requires nonzero outgoing expansion and is
therefore not suitable at the stationary end. Instead solve the actual
linear Raychaudhuri equation backwards from a prescribed terminal radius
and zero outgoing expansion, with the lapse and conformal shear as free
data. The solution is defined by the existing genuine characteristic ODE
and not by division by the expansion.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics

open TruthMines.BlackHoleUniqueness

def speedCoefficient (Ω : Vec4 → ℝ) (z : Vec4) : ℝ :=
  2 * pderiv4 1 Ω z / Ω z

def shearCoefficient (l m n : Vec4 → ℝ) (z : Vec4) : ℝ :=
  (1/8 : ℝ) * sphereMetricVShearSq4 l m n z

def radiusCoefficient (Ω l m n : Vec4 → ℝ) (i j : Fin 2) (z : Vec4) : ℝ :=
  if i = 0 then (if j = 0 then 0 else 1)
  else (if j = 0 then -shearCoefficient l m n z else speedCoefficient Ω z)

def radiusMatrix (Ω l m n : Vec4 → ℝ) :=
  matFinCLMField 2 (radiusCoefficient Ω l m n)

lemma radiusMatrix_fst (Ω l m n : Vec4 → ℝ) (z : Vec4) (v : Fin 2 → ℝ) :
    radiusMatrix Ω l m n z v 0 = v 1 := by
  simp [radiusMatrix,radiusCoefficient,Fin.sum_univ_two]

lemma radiusMatrix_snd (Ω l m n : Vec4 → ℝ) (z : Vec4) (v : Fin 2 → ℝ) :
    radiusMatrix Ω l m n z v 1 =
      speedCoefficient Ω z * v 1 - shearCoefficient l m n z * v 0 := by
  simp [radiusMatrix,radiusCoefficient,Fin.sum_univ_two]
  ring

def initialRadius (R : Vec4 → ℝ) (z : Vec4) (i : Fin 2) :=
  if i=0 then R z else 0

lemma initialRadius_reg {s : WithTop ℕ∞} {R : Vec4 → ℝ} {U : Set Vec4}
    (hR : ContDiffOn ℝ s R U) : ContDiffOn ℝ s (initialRadius R) U := by
  apply contDiffOn_vecFinField
  intro i
  by_cases hi : i=0
  · simpa [initialRadius,hi] using hR
  · simpa [initialRadius,hi] using (contDiffOn_const (c:=(0:ℝ)))

lemma speedCoefficient_reg {r : ℕ} {a b : ℝ} {Ω : Vec4→ℝ}
    (hΩ : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) Ω (cylH4 a b))
    (hp : ∀ z∈cylH4 a b, 0<Ω z) :
    ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) (speedCoefficient Ω) (cylH4 a b) := by
  have hr : ((r:ℕ∞):WithTop ℕ∞) ≤ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) := by norm_cast; omega
  exact (contDiffOn_const.mul (contDiffOn_pderiv4_of_open r 1 (isOpen_cylH4 a b) hΩ)).div
    (hΩ.of_le hr) (fun z hz => (hp z hz).ne')

lemma shearCoefficient_reg {r : ℕ} {a b : ℝ} {l m n : Vec4→ℝ}
    (hl : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) l (cylH4 a b))
    (hm : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) m (cylH4 a b))
    (hn : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) n (cylH4 a b))
    (hdet : ∀ z∈cylH4 a b,0<l z*n z-m z^2) :
    ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) (shearCoefficient l m n) (cylH4 a b) := by
  have hr : ((r:ℕ∞):WithTop ℕ∞) ≤ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) := by norm_cast; omega
  have hld := contDiffOn_pderiv4_of_open r 1 (isOpen_cylH4 a b) hl
  have hmd := contDiffOn_pderiv4_of_open r 1 (isOpen_cylH4 a b) hm
  have hnd := contDiffOn_pderiv4_of_open r 1 (isOpen_cylH4 a b) hn
  have hl' := hl.of_le hr
  have hm' := hm.of_le hr
  have hn' := hn.of_le hr
  have hd := (hl'.mul hn').sub (hm'.pow 2)
  have hne (z : Vec4) (hz : z∈cylH4 a b) : l z*n z-m z^2 ≠ 0 := (hdet z hz).ne'
  have h22 := ((hn'.mul hld).sub (hm'.mul hmd)).div hd hne
  have h23 := ((hn'.mul hmd).sub (hm'.mul hnd)).div hd hne
  have h32 := ((hm'.neg.mul hld).add (hl'.mul hmd)).div hd hne
  have h33 := ((hm'.neg.mul hmd).add (hl'.mul hnd)).div hd hne
  unfold shearCoefficient sphereMetricVShearSq4
  exact contDiffOn_const.mul
    (((h22.pow 2).add ((contDiffOn_const.mul h23).mul h32)).add (h33.pow 2))

lemma radiusMatrix_reg {r : ℕ} {a b : ℝ} {Ω l m n : Vec4→ℝ}
    (hΩ : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) Ω (cylH4 a b))
    (hl : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) l (cylH4 a b))
    (hm : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) m (cylH4 a b))
    (hn : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) n (cylH4 a b))
    (hp : ∀ z∈cylH4 a b, 0<Ω z)
    (hdet : ∀ z∈cylH4 a b,0<l z*n z-m z^2) :
    ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) (radiusMatrix Ω l m n) (cylH4 a b) := by
  apply contDiffOn_matFinCLMField
  intro i j
  fin_cases i <;> fin_cases j
  · change ContDiffOn ℝ _ (fun _=>0) _
    exact contDiffOn_const
  · change ContDiffOn ℝ _ (fun _=>1) _
    exact contDiffOn_const
  · change ContDiffOn ℝ _ (fun z=> -shearCoefficient l m n z) _
    exact (shearCoefficient_reg hl hm hn hdet).neg
  · change ContDiffOn ℝ _ (speedCoefficient Ω) _
    exact speedCoefficient_reg hΩ hp

/-- The actual radius and its longitudinal derivative, solved from the
terminal two optical conditions by the existing linear ODE. -/
def backwardRadius (P : Collar.Patch) (t : ℝ) (Ω l m n R : Vec4→ℝ) :
    Vec4 → Fin 2 → ℝ :=
  Collar.evolve P t (fun z=>radiusMatrix Ω l m n (projH4 z)) 0 (initialRadius R)

structure RadiusSolution (a b t : ℝ) (r : ℕ) (Ω l m n R : Vec4→ℝ)
    (Y : Vec4→Fin 2→ℝ) : Prop where
  regular : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) Y (cylH4 a b)
  projected : ∀ z,Y (projH4 z)=Y z
  terminal : ∀ z∈cylH4 a b,z 1=t → Y z=initialRadius R (mkVec4 0 t (z 2) (z 3))
  first : ∀ z∈cylH4 a b,pderiv4 1 (fun w=>Y w 0) z=Y z 1
  second : ∀ z∈cylH4 a b,z 0=0 →
    pderiv4 1 (fun w=>Y w 1) z =
      speedCoefficient Ω z*Y z 1-shearCoefficient l m n z*Y z 0

/-- Unconditional backward Raychaudhuri solution at finite regularity,
without a nonzero-expansion hypothesis. Positivity is proved separately
for the actual small collar perturbations. -/
theorem backwardRadius_spec (P : Collar.Patch) {r : ℕ} (hr : 1≤r) {t : ℝ}
    (ht : t∈Ioo P.lo P.hi) {Ω l m n R : Vec4→ℝ}
    (hΩ : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) Ω (cylH4 P.lo P.hi))
    (hl : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) l (cylH4 P.lo P.hi))
    (hm : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) m (cylH4 P.lo P.hi))
    (hn : ContDiffOn ℝ (((r+1:ℕ):ℕ∞):WithTop ℕ∞) n (cylH4 P.lo P.hi))
    (hR : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) R (cylH4 P.lo P.hi))
    (hΩp : ∀ z∈cylH4 P.lo P.hi,0<Ω z)
    (hdet : ∀ z∈cylH4 P.lo P.hi,0<l z*n z-m z^2) :
    RadiusSolution P.lo P.hi t r Ω l m n R (backwardRadius P t Ω l m n R) := by
  have hA : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞)
      (fun z=>radiusMatrix Ω l m n (projH4 z)) (cylH4 P.lo P.hi) :=
    (radiusMatrix_reg hΩ hl hm hn hΩp hdet).comp
      contDiff_projH4.contDiffOn fun _ hz => projH4_mem_cylH4.mpr hz
  have hF : ContDiffOn ℝ ((r:ℕ∞):WithTop ℕ∞) (0 : Vec4→Fin 2→ℝ) (cylH4 P.lo P.hi) :=
    contDiffOn_const
  have hI := initialRadius_reg hR
  unfold backwardRadius
  rw [Collar.evolve_eq ht hA.continuousOn hF.continuousOn (initialRadius R)]
  refine ⟨contDiffOn_solveLinearVODE ht hA hF hI,
    solveLinearVODE_projH4 ht hA.continuousOn hF.continuousOn _,?_,?_,?_⟩
  · intro z hz hzt
    exact solveLinearVODE_at_v0 ht hA.continuousOn hF.continuousOn _ hz hzt
  · intro z hz
    rw [pderiv4_one_solveLinearVODE hr ht hA hF hI hz 0,radiusMatrix_fst]
    simp
  · intro z hz hz0
    rw [pderiv4_one_solveLinearVODE hr ht hA hF hI hz 1]
    simp [projH4_eq_self hz0,radiusMatrix_snd]

/-- The backward solution satisfies the exact Ricci constraint wherever
the realized radius is positive, including its zero-expansion end. -/
theorem RadiusSolution.ray {a b t : ℝ} {r : ℕ} (hr : 2≤r)
    {Ω l m n R : Vec4→ℝ} {Y : Vec4→Fin 2→ℝ}
    (h : RadiusSolution a b t r Ω l m n R Y)
    (hΩ : ContDiffOn ℝ 2 Ω (cylH4 a b))
    (hl : ContDiffOn ℝ 2 l (cylH4 a b))
    (hm : ContDiffOn ℝ 2 m (cylH4 a b))
    (hn : ContDiffOn ℝ 2 n (cylH4 a b))
    (hΩp : ∀ z∈cylH4 a b,0<Ω z)
    (hYp : ∀ z∈cylH4 a b,0<Y z 0)
    (hlp : ∀ z∈cylH4 a b,0<l z)
    (hdet : ∀ z∈cylH4 a b,0<l z*n z-m z^2)
    (hdetv : ∀ z∈cylH4 a b,z 0=0 →
      n z*pderiv4 1 l z+l z*pderiv4 1 n z-2*m z*pderiv4 1 m z=0)
    {z : Vec4} (hz : z∈cylH4 a b) (hz0 : z 0=0) :
    ricci4 (jetDoubleNullMetric4 (stage0JetData4 Ω
      (fun w=>Y w 0^2*l w) (fun w=>Y w 0^2*m w) (fun w=>Y w 0^2*n w))) z 1 1=0 := by
  have h2le : (2:WithTop ℕ∞) ≤ ((r:ℕ∞):WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr hr)
  have hy : ContDiffOn ℝ 2 (fun w=>Y w 0) (cylH4 a b) :=
    ((contDiffOn_pi.mp h.regular) 0).of_le h2le
  have he : pderiv4 1 (fun w=>Y w 0) =ᶠ[𝓝 z] (fun w=>Y w 1) := by
    filter_upwards [(isOpen_cylH4 a b).mem_nhds hz] with w hw
    exact h.first w hw
  have h₂ : pderiv4 1 (pderiv4 1 (fun w=>Y w 0)) z =
      pderiv4 1 (fun w=>Y w 1) z := pderiv4_eq_of_eventuallyEq he 1
  rw [ricci4_stage0_one_one hΩ hy hl hm hn hΩp hYp hlp hdet hdetv hz hz0,
    h₂,h.second z hz hz0,h.first z hz]
  unfold speedCoefficient shearCoefficient
  ring

/-! The same concrete radius family depends smoothly on Sobolev
controls. This is the representation needed by the actual nonlinear
characteristic flow, rather than a pointwise family of solutions. -/

open Collar

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : Patch} {s : ℕ} {Ω L M N R : Collar.Field X}

lemma radiusCoefficient_rep (h : Coeff P s Ω L M N) (i j : Fin 2) :
    Rep P s (fun x=>radiusCoefficient (Ω x) (L x) (M x) (N x) i j) := by
  have hd := h.determinant
  have h22 := ((h.yy.mul h.dxx).sub (h.xy.mul h.dxy)).div hd h.det
  have h23 := ((h.yy.mul h.dxy).sub (h.xy.mul h.dyy)).div hd h.det
  have h32 := ((h.xy.neg.mul h.dxx).add (h.xx.mul h.dxy)).div hd h.det
  have h33 := ((h.xy.neg.mul h.dxy).add (h.xx.mul h.dyy)).div hd h.det
  have hS : Rep P s (fun x=>shearCoefficient (L x) (M x) (N x)) :=
    (((h22.squared.add ((h23.scale 2).mul h32)).add h33.squared).scale (1/8))
  have hD : Rep P s (fun x=>speedCoefficient (Ω x)) :=
    (h.dlapse.scale 2).div h.lapse h.pos
  fin_cases i <;> fin_cases j
  · change Rep P s (fun _ _=>0)
    exact Rep.const 0
  · change Rep P s (fun _ _=>1)
    exact Rep.const 1
  · change Rep P s (fun x z=> -shearCoefficient (L x) (M x) (N x) z)
    exact hS.neg
  · change Rep P s (fun x=>speedCoefficient (Ω x))
    exact hD

theorem backwardRadius_rep (h : Coeff P s Ω L M N) (hR : Rep P s R) {t : ℝ}
    (ht : t∈Ioo P.lo P.hi) :
    VRep P s (fun x=>backwardRadius P t (Ω x) (L x) (M x) (N x) (R x)) := by
  unfold backwardRadius
  let B (x : X) (z : Vec4) := radiusMatrix (Ω x) (L x) (M x) (N x) (projH4 z)
  have hB : MRep P s B := by
    change MRep P s (fun x z=>matFinCLMField 2
      (fun i j w=>radiusCoefficient (Ω x) (L x) (M x) (N x) i j (projH4 w)) z)
    exact MRep.matrix fun i j => (radiusCoefficient_rep h i j).proj
  have hI : VRep P s (fun x=>initialRadius (R x)) := by
    intro i
    fin_cases i
    · change Rep P s R
      exact hR
    · change Rep P s (fun _ _=>0)
      exact Rep.const 0
  exact evolve_rep (a:=fun _=>t) contDiff_const ht hB (fun _=>Rep.const 0) hI
    (fun x z=>by simp [B,projH4_idem]) (fun _ _=>rfl)

end TruthMines.SubextremalKerrHorizonGluing.Optics
