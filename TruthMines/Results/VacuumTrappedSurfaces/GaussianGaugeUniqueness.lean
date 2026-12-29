module

public import TruthMines.Results.VacuumTrappedSurfaces.LocalGaussianVacuum
public import TruthMines.Results.VacuumTrappedSurfaces.IsometryGermRigidity
public import TruthMines.Core.Analysis.ODE.LocalFlow

/-! # Uniqueness in the Gaussian gauge

A marked vacuum isometry has identity initial jet. In unit-lapse and
zero-shift coordinates each time line is an affine geodesic. Preservation
of the genuine connection and ODE uniqueness therefore force the isometry
itself to be the identity germ along the initial hypersurface.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Matrix Metric
open scoped ContDiff Topology BigOperators
open TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.VacuumTrappedSurfaces.IsometryGerm
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ

/-- Every coordinate time line is an actual affine geodesic in Gaussian gauge. -/
theorem IsGaussianBlock.christoffel_time_time {h : Sym2Field4} {O : Set Vec4}
    (B : IsGaussianBlock h O) (oO : IsOpen O) {x : Vec4} (hx : x∈O) (k : Fin 4) :
    christoffel4 h x k 0 0 = 0 := by
  have d (i a : Fin 4) : pderiv4 i (fun z => h z 0 a) x = 0 := by
    have eq : (fun z => h z 0 a) =ᶠ[𝓝 x] (fun _ : Vec4 => if a = 0 then -1 else 0) := by
      filter_upwards [oO.mem_nhds hx] with z hz
      refine Fin.cases ?_ (fun j => ?_) a
      · simp [B.unit z hz]
      · simp [B.orthogonal z hz]
    rw [pderiv4_eq_of_eventuallyEq eq]
    simp [pderiv4]
  simp only [christoffel4,d,add_zero,sub_zero,mul_zero,Finset.sum_const_zero]

/-- Coordinate acceleration from the true Christoffel symbols. -/
def acceleration (h : Sym2Field4) (x v : Vec4) : Vec4 :=
  -(∑ k : Fin 4,(∑ i : Fin 4,∑ j : Fin 4,christoffel4 h x k i j * v i * v j) • basisVec4 k)

@[simp] theorem acceleration_apply (h : Sym2Field4) (x v : Vec4) (k : Fin 4) :
    acceleration h x v k = -(∑ i : Fin 4,∑ j : Fin 4,christoffel4 h x k i j * v i * v j) := by
  simp [acceleration,PiLp.neg_apply,basisVec4_apply,mul_ite]

/-- The coordinate component expression of `GeodesicExponential.spray`:
the second-order geodesic equation is a smooth first-order system on
the position--velocity domain. Here the input is the established
four-dimensional PDE Christoffel array, rather than a bundled connection
symbol; uniqueness uses the shared first-order ODE theorem. -/
def geodesicField (h : Sym2Field4) (q : ℝ × (Vec4 × Vec4)) : Vec4 × Vec4 :=
  (q.2.2,acceleration h q.2.1 q.2.2)

theorem geodesicField_smooth {h : Sym2Field4} {O : Set Vec4} (vac : SatisfiesEinsteinVacuum4 h O) :
    ContDiffOn ℝ 1 (geodesicField h) ((univ : Set ℝ) ×ˢ (O ×ˢ (univ : Set Vec4))) := by
  let Q := (univ : Set ℝ) ×ˢ (O ×ˢ (univ : Set Vec4))
  have p : ContDiffOn ℝ 1 (fun z : ℝ × (Vec4 × Vec4) => z.2.1) Q :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have v : ContDiffOn ℝ 1 (fun z : ℝ × (Vec4 × Vec4) => z.2.2) Q :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have vel (i : Fin 4) : ContDiffOn ℝ 1 (fun z : ℝ × (Vec4 × Vec4) => z.2.2 i) Q :=
    (EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ).contDiff.comp_contDiffOn v
  have Γ (k i j : Fin 4) := ((contDiffOn_christoffel4 vac.isOpen_domain vac.smooth
    (fun x hx => ne_of_lt (vac.lorentzian x hx).det_neg) k i j).of_le (by simp : (1:ℕ∞) ≤ ∞)).comp p
      (fun _ hz => hz.2.1)
  refine v.prodMk ?_
  unfold acceleration
  exact (ContDiffOn.sum fun k _ => ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((Γ k i j).mul (vel i)).mul (vel j)).smul contDiffOn_const)).neg

private theorem acceleration_time {h : Sym2Field4} {O : Set Vec4} (B : IsGaussianBlock h O)
    (oO : IsOpen O) {x : Vec4} (hx : x∈O) : acceleration h x (basisVec4 0) = 0 := by
  ext k
  simp [B.christoffel_time_time oO hx,basisVec4_apply]

/-- The actual affine time line through an initial point. -/
def timeLine (y : Vec3) (t : ℝ) : Vec4 := initialSlice y + t • basisVec4 0

@[simp] theorem timeLine_zero (y : Vec3) : timeLine y 0 = initialSlice y := by simp [timeLine]

@[simp] theorem timeLine_split (y : Vec3) (t : ℝ) : splitChart (timeLine y t) = (t,y) := by
  rw [timeLine,map_add,map_smul,split_initial,basisVec4,split_time_axis]
  simp

theorem timeLine_hasDerivAt (y : Vec3) (t : ℝ) : HasDerivAt (timeLine y) (basisVec4 0) t := by
  have H := (hasDerivAt_const t (initialSlice y)).add ((hasDerivAt_id t).smul_const (basisVec4 0))
  change HasDerivAt (fun s : ℝ => initialSlice y + s • basisVec4 0) (0 + (1 : ℝ) • basisVec4 0) t at H
  change HasDerivAt (fun s : ℝ => initialSlice y + s • basisVec4 0) (basisVec4 0) t
  simpa only [one_smul,zero_add] using H

/-- A smooth isometry between two Gaussian metrics fixing the time-zero
slice and its full first jet fixes an entire spacetime neighborhood. -/
theorem gaussian_isometry_germ_eq_id {h₁ h₂ : Sym2Field4} {O₁ O₂ U V : Set Vec4} {F : Vec4 → Vec4}
    (vac₁ : SatisfiesEinsteinVacuum4 h₁ O₁) (vac₂ : SatisfiesEinsteinVacuum4 h₂ O₂)
    (B₁ : IsGaussianBlock h₁ O₁) (B₂ : IsGaussianBlock h₂ O₂)
    (iso : IsLocalIsometry4 ⊤ h₁ h₂ U V F) (inc₁ : U ⊆ O₁) (inc₂ : V ⊆ O₂)
    {Ω : Set Vec3} (oΩ : IsOpen Ω) {p : Vec3} (hp : p∈Ω)
    (pU : initialSlice p∈U) (p₂ : initialSlice p∈O₂)
    (fix : ∀ y∈Ω,initialSlice y∈U → F (initialSlice y) = initialSlice y ∧
      jacobianMat4 F (initialSlice y) = 1) : F =ᶠ[𝓝 (initialSlice p)] id := by
  let R := splitChart.symm ⁻¹' (U ∩ O₂)
  have oR : IsOpen R := (iso.isOpen_src.inter vac₂.isOpen_domain).preimage splitChart.symm.continuous
  have pR : ((0:ℝ),p)∈R := by
    change splitChart.symm (0,p) ∈ U ∩ O₂
    rw [←timeLine_split p 0,splitChart.symm_apply_apply,timeLine_zero]
    exact ⟨pU,p₂⟩
  obtain ⟨T,hT,W,hW,hTW⟩ := mem_nhds_prod_iff.mp (oR.mem_nhds pR)
  obtain ⟨r,hr,hTr⟩ := Metric.mem_nhds_iff.mp hT
  let J := Ioo (-r) r
  let W' := W ∩ Ω
  have hW' : W'∈𝓝 p := inter_mem hW (oΩ.mem_nhds hp)
  have j0 : (0:ℝ)∈J := ⟨neg_lt_zero.mpr hr,hr⟩
  have domain (t : ℝ) (ht : t∈J) (y : Vec3) (hy : y∈W') : timeLine y t∈U ∩ O₂ := by
    have rt : (t,y)∈R := hTW ⟨hTr (by simpa [Real.dist_eq] using abs_lt.mpr ht),hy.1⟩
    change splitChart.symm (t,y) ∈ U ∩ O₂ at rt
    rwa [←timeLine_split y t,splitChart.symm_apply_apply] at rt
  have all (y : Vec3) (hy : y∈W') : EqOn (F ∘ timeLine y) (timeLine y) J := by
    let l := timeLine y
    let a := basisVec4 0
    let P := fun t : ℝ => (F (l t), fderiv ℝ F (l t) a)
    let Q := fun t : ℝ => (l t,a)
    let D := (univ : Set ℝ) ×ˢ (O₂ ×ˢ (univ : Set Vec4))
    have oD : IsOpen D := isOpen_univ.prod (vac₂.isOpen_domain.prod isOpen_univ)
    have hP (t : ℝ) (ht : t∈J) :
        HasDerivAt P (geodesicField h₂ (t,P t)) t ∧ (t,P t)∈D := by
      have tu := (domain t ht y hy).1
      have ft := inc₂ (iso.mapsTo tu)
      have sf := iso.contDiff.contDiffAt (iso.isOpen_src.mem_nhds tu)
      have v₁ := sf.differentiableAt (by simp)
      have v₂ := (sf.fderiv_right (by simp) : ContDiffAt ℝ 1 (fderiv ℝ F) (l t)).differentiableAt one_ne_zero
      have l' := timeLine_hasDerivAt y t
      have dp := v₁.hasFDerivAt.comp_hasDerivAt t l'
      have dv := ((v₂.hasFDerivAt.comp_hasDerivAt t l').clm_apply (hasDerivAt_const t a))
      have hess : fderiv ℝ (fderiv ℝ F) (l t) a a = acceleration h₂ (F (l t)) (fderiv ℝ F (l t) a) := by
        ext k
        rw [acceleration_apply]
        have h := hess_isometry_axis iso (fun i j => ((vac₂.smooth i j).mono inc₂).of_le (by simp))
          (fun z hz => (vac₂.lorentzian z (inc₂ hz)).isSymm)
          (fun z hz => ne_of_lt (vac₂.lorentzian z (inc₂ hz)).det_neg) tu k 0 0
        change (fderiv ℝ (fderiv ℝ F) (l t) a a) k = _ at h
        simp only [B₁.christoffel_time_time vac₁.isOpen_domain (inc₁ tu),mul_zero,sum_const_zero,zero_sub] at h
        simpa only [a,jacobianMat4_eq_fderiv_apply v₁] using h
      have rate : HasDerivAt (fun t => fderiv ℝ F (l t) a) (acceleration h₂ (F (l t)) (fderiv ℝ F (l t) a)) t := by
        have dv' : HasDerivAt (fun t => fderiv ℝ F (l t) a) (fderiv ℝ (fderiv ℝ F) (l t) a a) t := by
          simpa only [Function.comp_def,map_zero,add_zero] using dv
        rwa [hess] at dv'
      exact ⟨dp.prodMk rate,trivial,ft,trivial⟩
    have hQ (t : ℝ) (ht : t∈J) :
        HasDerivAt Q (geodesicField h₂ (t,Q t)) t ∧ (t,Q t)∈D := by
      have to₂ := (domain t ht y hy).2
      have H := (timeLine_hasDerivAt y t).prodMk (hasDerivAt_const t a)
      have z : acceleration h₂ (l t) a = 0 := acceleration_time B₂ vac₂.isOpen_domain to₂
      exact ⟨by simpa only [geodesicField,Q,z] using H,trivial,to₂,trivial⟩
    have tu0 := (domain 0 j0 y hy).1
    have initial := fix y hy.2 (by simpa only [timeLine_zero] using tu0)
    have dF := (iso.contDiff.contDiffAt (iso.isOpen_src.mem_nhds tu0)).differentiableAt (by simp)
    have d0 : fderiv ℝ F (l 0) a = a := by
      ext k
      change fderiv ℝ F (l 0) (basisVec4 0) k = basisVec4 0 k
      rw [←jacobianMat4_eq_fderiv_apply dF,timeLine_zero,initial.2]
      simp [Matrix.one_apply,basisVec4_apply]
    have pq : P 0 = Q 0 := Prod.ext (by simpa [P,Q,l] using initial.1) d0
    have eq := TruthMines.Core.Analysis.ODE.eqOn_of_hasDerivAt_Ioo oD (geodesicField_smooth vac₂) j0 hP hQ pq
    exact fun t ht => congrArg Prod.fst (eq ht)
  have rect : J ×ˢ W' ∈ 𝓝 ((0:ℝ),p) :=
    mem_nhds_prod_iff.mpr ⟨J,isOpen_Ioo.mem_nhds j0,W',hW',subset_rfl⟩
  have rect' : J ×ˢ W' ∈ 𝓝 (splitChart (initialSlice p)) := by rw [split_initial]; exact rect
  have ev : ∀ᶠ z in 𝓝 (initialSlice p), splitChart z∈J ×ˢ W' :=
    (splitChart.continuous.continuousAt (x := initialSlice p)).tendsto.eventually rect'
  filter_upwards [ev] with z hz
  have E := all (splitChart z).2 hz.2 hz.1
  have line : timeLine (splitChart z).2 (splitChart z).1 = z := splitChart.injective ((timeLine_split _ _).trans (Prod.eta _))
  change F (timeLine (splitChart z).2 (splitChart z).1) = timeLine (splitChart z).2 (splitChart z).1 at E
  rw [line] at E
  exact E

/-- Thus any two normalized local vacuum Gaussian gauges with the same
initial data agree as tensors on a neighborhood of every shared initial point. -/
theorem gaussian_vacuum_germ_unique {Ω : Set Vec3} (oΩ : IsOpen Ω) {p : Vec3} (hp : p∈Ω)
    (g k : Sym2Field3) (pos : ∀ y∈Ω,(g y).PosDef)
    {O₁ O₂ : Set Vec4} (h₁ h₂ : Sym2Field4)
    (vac₁ : SatisfiesEinsteinVacuum4 h₁ O₁) (vac₂ : SatisfiesEinsteinVacuum4 h₂ O₂)
    (B₁ : IsGaussianBlock h₁ O₁) (B₂ : IsGaussianBlock h₂ O₂)
    (p₁ : initialSlice p∈O₁) (p₂ : initialSlice p∈O₂)
    (ini₁ : ∀ y∈Ω,initialSlice y∈O₁ → h₁ (initialSlice y) = border (-1) 0 (g y) ∧
      ∀ i j : Fin 3,-christoffel4 h₁ (initialSlice y) 0 i.succ j.succ = k y i j)
    (ini₂ : ∀ y∈Ω,initialSlice y∈O₂ → h₂ (initialSlice y) = border (-1) 0 (g y) ∧
      ∀ i j : Fin 3,-christoffel4 h₂ (initialSlice y) 0 i.succ j.succ = k y i j) :
    h₁ =ᶠ[𝓝 (initialSlice p)] h₂ := by
  obtain ⟨F,pF,inc₁,inc₂,iso,_,fix⟩ := slice_normalized_geometric_uniqueness oΩ hp g k pos h₁ h₂ vac₁ vac₂ p₁ p₂ ini₁ ini₂
  have same := gaussian_isometry_germ_eq_id vac₁ vac₂ B₁ B₂ iso inc₁ inc₂ oΩ hp pF p₂ fix
  filter_upwards [same,same.eventuallyEq_nhds,F.open_source.mem_nhds pF] with z ez germ hz
  have J : jacobianMat4 F z = 1 := by
    ext i j
    rw [jacobianMat4_eq_fderiv_apply ((iso.contDiff.contDiffAt (F.open_source.mem_nhds hz)).differentiableAt (by simp)),germ.fderiv_eq,fderiv_id]
    simp [basisVec4_apply,Matrix.one_apply]
  have eq := iso.pullback_metric z hz
  simpa only [pullbackSym2_4,J,ez,id_eq,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one] using eq.symm

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
