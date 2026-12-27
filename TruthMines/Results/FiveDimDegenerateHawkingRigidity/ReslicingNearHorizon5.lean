/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingTransverseKilling5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma sectionMetric_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : Fin 3) :
    beltPeriodic (fun x => S.sectionChartMetric3 g x a b) := by
  intro x hx
  have hz := (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
  obtain ⟨h1,h2⟩ := embedBelt3_5_shift_period x
  constructor
  · change S.sectionChartMetric3 g (shiftBelt x (2*Real.pi) 0) a b=S.sectionChartMetric3 g x a b
    rw [sectionChartMetric3_eq_collarBeltMetric5 S g (shiftBelt_mem hx _ _) ,
      sectionChartMetric3_eq_collarBeltMetric5 S g hx,h1,collarBeltMetric5_periodShift1 S g hz]
  · change S.sectionChartMetric3 g (shiftBelt x 0 (2*Real.pi)) a b=S.sectionChartMetric3 g x a b
    rw [sectionChartMetric3_eq_collarBeltMetric5 S g (shiftBelt_mem hx _ _) ,
      sectionChartMetric3_eq_collarBeltMetric5 S g hx,h2,collarBeltMetric5_periodShift2 S g hz]

lemma sectionMetric_angularInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (a b : Fin 3) :
    beltAngularInvariant (fun x => S.sectionChartMetric3 g x a b) := by
  intro x hx c d
  let f : Vec3→ℝ := fun x => S.sectionChartMetric3 g x a b
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3 := sectionChartMetric3_smooth D a b
  have hp : beltPeriodic f := sectionMetric_periodic D a b
  have hcont := (smooth_shiftBelt_pair hx hf).continuous
  have hper1 (c d : ℝ) : f (shiftBelt x (c+2*Real.pi) d)=f (shiftBelt x c d) := by
    simpa only [shiftBelt_add,add_zero] using (hp (shiftBelt x c d) (shiftBelt_mem hx c d)).1
  have hper2 (c d : ℝ) : f (shiftBelt x c (d+2*Real.pi))=f (shiftBelt x c d) := by
    simpa only [shiftBelt_add,add_zero] using (hp (shiftBelt x c d) (shiftBelt_mem hx c d)).2
  have horb (t : ℝ) : f (shiftBelt x (t*Ω₁) (t*Ω₂))=f (shiftBelt x 0 0) := by
    rw [shiftBelt_eq,shiftBelt_eq]
    have h := congr_fun (congr_fun (sectionMetric_helixInvariant D (show x 0∈Ioo (-1:ℝ) 1 from hx)
      (x 1) (x 2) t) a) b
    simpa [f] using h
  have h := constant_on_torus2_of_orbit_const hΩ₁ hIrr
    (f := fun c d => f (shiftBelt x c d)) hcont hper1 hper2 horb c d
  simpa only [shiftBelt_zero] using h

lemma sectionChristoffel_angularInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (a b c : Fin 3) :
    beltAngularInvariant (fun x => christoffel3 (S.sectionChartMetric3 g) x a b c) := by
  intro x hx u v
  have hm : S.sectionChartMetric3 g (shiftBelt x u v)=S.sectionChartMetric3 g x := by
    ext i j
    exact sectionMetric_angularInvariant D hΩ₁ hIrr i j x hx u v
  have hd (i j k : Fin 3) := beltAngularInvariant_pderiv3 (sectionChartMetric3_smooth D j k)
    (sectionMetric_angularInvariant D hΩ₁ hIrr j k) i x hx u v
  change christoffel3 (S.sectionChartMetric3 g) (shiftBelt x u v) a b c=
    christoffel3 (S.sectionChartMetric3 g) x a b c
  unfold christoffel3 Coordinate.christoffel
  rw [hm]
  simp_rw [hd]

lemma sectionRicci_angularInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (a b : Fin 3) :
    beltAngularInvariant (fun x => ricci3 (S.sectionChartMetric3 g) x a b) := by
  intro x hx u v
  have hΓ (i j k : Fin 3) := sectionChristoffel_angularInvariant D hΩ₁ hIrr i j k x hx u v
  have hd (i j k l : Fin 3) := beltAngularInvariant_pderiv3 (contDiffOn_christoffel3_section D j k l)
    (sectionChristoffel_angularInvariant D hΩ₁ hIrr j k l) i x hx u v
  change ricci3 (S.sectionChartMetric3 g) (shiftBelt x u v) a b=ricci3 (S.sectionChartMetric3 g) x a b
  unfold ricci3 Coordinate.ricci riemann3 Coordinate.riemann
  simp_rw [hΓ,hd]

lemma rescaledTensor_angularInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁)) (a b : Fin 3) :
    beltAngularInvariant (fun x => rescaledHorizonTensor S g x a b) := by
  intro x hx u v
  have hΓ (i j k : Fin 3) := sectionChristoffel_angularInvariant D hΩ₁ hIrr i j k x hx u v
  have hB (i : Fin 3) := rescaledTwist_angularInvariant D hΩ₁ hIrr i x hx u v
  have hd (i j : Fin 3) := beltAngularInvariant_pderiv3 (rescaledTwist_smooth D j)
    (rescaledTwist_angularInvariant D hΩ₁ hIrr j) i x hx u v
  have hr := sectionRicci_angularInvariant D hΩ₁ hIrr a b x hx u v
  change rescaledHorizonTensor S g (shiftBelt x u v) a b=rescaledHorizonTensor S g x a b
  unfold rescaledHorizonTensor covDerivCovec3
  simp_rw [hr,hΓ,hB,hd]

lemma averageBelt_const (c : ℝ) (x : Vec3) : averageBelt (fun _ => c) x=c :=
  boxAverage_const c

lemma averageBelt_const_mul (c : ℝ) (f : Vec3→ℝ) (x : Vec3) :
    averageBelt (fun y => c*f y) x=c*averageBelt f x :=
  boxAverage_const_mul c _

lemma averageBelt_sub {f g : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g beltDomain3) {x : Vec3} (hx : x∈beltDomain3) :
    averageBelt (fun y => f y-g y) x=averageBelt f x-averageBelt g x :=
  boxAverage_sub_smooth (smooth_shiftBelt_pair hx hf) (smooth_shiftBelt_pair hx hg)

lemma averageBelt_add {f g : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g beltDomain3) {x : Vec3} (hx : x∈beltDomain3) :
    averageBelt (fun y => f y+g y) x=averageBelt f x+averageBelt g x := by
  have h : (fun y => f y+g y)=fun y => f y-(-1:ℝ)*g y := by funext y; ring
  rw [h,averageBelt_sub hf (contDiffOn_const.mul hg) hx,averageBelt_const_mul]
  ring

lemma averageBelt_invariant_mul {f g : Vec3→ℝ} (hi : beltAngularInvariant f)
    {x : Vec3} (hx : x∈beltDomain3) :
    averageBelt (fun y => f y*g y) x=f x*averageBelt g x := by
  unfold averageBelt
  simp_rw [hi x hx,boxAverage_const_mul]

lemma averageBelt_pderiv {f : Vec3→ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f beltDomain3)
    {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    averageBelt (pderiv3 a f) x=pderiv3 a (averageBelt f) x :=
  (fderiv_averageBelt hf hx (basisVec3 a)).symm

lemma normalizedBeltA_average_partial_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    averageBelt (pderiv3 a (normalizedBeltA S g)) x=0 := by
  rw [averageBelt_pderiv (normalizedBeltA_smooth D) hx]
  have h : averageBelt (normalizedBeltA S g)=ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact normalizedBeltA_average_eq_one D hy
  rw [pderiv3_congr_at h a]
  simp [pderiv3,Coordinate.partialAlong]

lemma normalizedBeltA_average_second_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    averageBelt (pderiv3 a (pderiv3 b (normalizedBeltA S g))) x=0 := by
  rw [averageBelt_pderiv (contDiffOn_pderiv3 isOpen_beltDomain3 (normalizedBeltA_smooth D) b) hx]
  have h : averageBelt (pderiv3 b (normalizedBeltA S g))=ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_beltDomain3.mem_nhds hx] with y hy
    exact normalizedBeltA_average_partial_zero D hy b
  rw [pderiv3_congr_at h a]
  simp [pderiv3,Coordinate.partialAlong]

lemma normalizedBeltA_average_hess_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    averageBelt (fun y => covHess (S.sectionChartMetric3 g) (normalizedBeltA S g) y a b) x=0 := by
  let A := normalizedBeltA S g
  let Γ := fun c y => christoffel3 (S.sectionChartMetric3 g) y c a b
  have hΓ (c : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (Γ c) beltDomain3 :=
    contDiffOn_christoffel3_section D c a b
  have hd (c : Fin 3) : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv3 c A) beltDomain3 :=
    contDiffOn_pderiv3 isOpen_beltDomain3 (normalizedBeltA_smooth D) c
  have hp (c : Fin 3) := (hΓ c).mul (hd c)
  have hav (c : Fin 3) : averageBelt (fun y => Γ c y*pderiv3 c A y) x=0 := by
    rw [averageBelt_invariant_mul (sectionChristoffel_angularInvariant D hΩ₁ hIrr c a b) hx,
      normalizedBeltA_average_partial_zero D hx,mul_zero]
  unfold covHess covDerivCovec3
  simp only [Fin.sum_univ_three]
  change averageBelt (fun y => pderiv3 a (pderiv3 b A) y-
    (Γ 0 y*pderiv3 0 A y+Γ 1 y*pderiv3 1 A y+Γ 2 y*pderiv3 2 A y)) x=0
  rw [averageBelt_sub (contDiffOn_pderiv3 isOpen_beltDomain3 (hd b) a) ((hp 0).add (hp 1) |>.add (hp 2)) hx,
    averageBelt_add ((hp 0).add (hp 1)) (hp 2) hx,averageBelt_add (hp 0) (hp 1) hx,
    normalizedBeltA_average_second_zero D hx,hav 0,hav 1,hav 2]
  ring

lemma transverseJ_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : Fin 3) :
    beltPeriodic (fun x => transverseJ S g x a b) := by
  intro x hx
  have h := radialJet_periodic D.vacuum (embedBelt3_5_mem_collarBeltRegSet5 D hx).1.1
    (spatialIdx5 b) (spatialIdx5 a)
  obtain ⟨h1,h2⟩ := embedBelt3_5_shift_period x
  constructor <;> simp only [transverseJ]
  · rw [h1,h.1]
  · rw [h2,h.2]

lemma rescaledTransverseJ_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => rescaledTransverseJ S g x a b) beltDomain3 :=
  (normalizedBeltA_smooth D).mul (transverseJ_smooth D a b)

lemma rescaledTransverseJ_periodic {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (a b : Fin 3) :
    beltPeriodic (fun x => rescaledTransverseJ S g x a b) := by
  intro x hx
  have hF := normalizedBeltF_periodic D x hx
  have hJ := transverseJ_periodic D a b x hx
  change transverseJ S g (shiftBelt x (2*Real.pi) 0) a b=_ ∧
    transverseJ S g (shiftBelt x 0 (2*Real.pi)) a b=_ at hJ
  constructor <;> simp only [rescaledTransverseJ,normalizedBeltA]
  · rw [hF.1,hJ.1]
  · rw [hF.2,hJ.2]

/-- The transverse Killing identity forces the complete intrinsic
near-horizon tensor equation, not only its trace. -/
theorem rescaledHorizonTensor_eq_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    rescaledHorizonTensor S g x a b=0 := by
  let A := normalizedBeltA S g
  let H := fun y => covHess (S.sectionChartMetric3 g) A y a b
  let B := rescaledTwist S g
  let E := rescaledHorizonTensor S g
  let J := fun y => rescaledTransverseJ S g y a b
  have hA := normalizedBeltA_smooth D
  have hB (i : Fin 3) := rescaledTwist_smooth D i
  have hd (i : Fin 3) := contDiffOn_pderiv3 isOpen_beltDomain3 hA i
  have hΓ (i : Fin 3) := contDiffOn_christoffel3_section D i a b
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H beltDomain3 := by
    unfold H covHess covDerivCovec3
    exact (contDiffOn_pderiv3 isOpen_beltDomain3 (hd b) a).sub
      (ContDiffOn.sum fun i _ => (hΓ i).mul (hd i))
  have h₀ := averageBelt_angular_derivative_zero (rescaledTransverseJ_smooth D a b)
    (rescaledTransverseJ_periodic D a b) hx Ω₁ Ω₂
  have heq : (fun u v => fderiv ℝ J (shiftBelt x u v) (angularVector Ω₁ Ω₂))=
      fun u v => H (shiftBelt x u v) +
        (1/2:ℝ)*(B (shiftBelt x u v) a*pderiv3 b A (shiftBelt x u v)+
          B (shiftBelt x u v) b*pderiv3 a A (shiftBelt x u v)) -
        ((1/2:ℝ)*E x a b)*A (shiftBelt x u v) := by
    funext u v
    change beltLie Ω₁ Ω₂ J (shiftBelt x u v)=_
    rw [vacuum_transverseKilling_identity D (shiftBelt_mem hx u v)]
    have hi : E (shiftBelt x u v) a b=E x a b :=
      rescaledTensor_angularInvariant D hΩ₁ hIrr a b x hx u v
    change _-_*(E (shiftBelt x u v) a b)=_
    rw [hi]
    ring
  change boxAverage (fun u v => fderiv ℝ J (shiftBelt x u v) (angularVector Ω₁ Ω₂))=0 at h₀
  rw [heq] at h₀
  change averageBelt (fun y => H y+(1/2:ℝ)*(B y a*pderiv3 b A y+B y b*pderiv3 a A y)-
    ((1/2:ℝ)*E x a b)*A y) x=0 at h₀
  have hBa := (hB a).mul (hd b)
  have hBb := (hB b).mul (hd a)
  have hsum := (contDiffOn_const (c := (1/2:ℝ))).mul (hBa.add hBb)
  rw [averageBelt_sub (hH.add hsum) (contDiffOn_const.mul hA) hx,
    averageBelt_add hH hsum hx,averageBelt_const_mul,averageBelt_add hBa hBb hx,
    averageBelt_invariant_mul (rescaledTwist_angularInvariant D hΩ₁ hIrr a) hx,
    averageBelt_invariant_mul (rescaledTwist_angularInvariant D hΩ₁ hIrr b) hx,
    averageBelt_const_mul,normalizedBeltA_average_hess_zero D hΩ₁ hIrr hx,
    normalizedBeltA_average_partial_zero D hx,normalizedBeltA_average_partial_zero D hx,
    normalizedBeltA_average_eq_one D hx] at h₀
  change E x a b=0
  linarith

theorem vacuum_rescaled_transverse_equation {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    beltLie Ω₁ Ω₂ (fun y => rescaledTransverseJ S g y a b) x =
      covHess (S.sectionChartMetric3 g) (normalizedBeltA S g) x a b+
      (1/2:ℝ)*(rescaledTwist S g x a*pderiv3 b (normalizedBeltA S g) x+
        rescaledTwist S g x b*pderiv3 a (normalizedBeltA S g) x) := by
  rw [vacuum_transverseKilling_identity D hx,rescaledHorizonTensor_eq_zero D hΩ₁ hIrr hx,mul_zero,sub_zero]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
