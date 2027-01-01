module

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra
noncomputable section

section ActualMatrixForms

variable {g m n p k : ℕ}

/-- Matrix of genuine alternating covectors on the affine cover, with
the form degree retained, not merely a list of independent coefficients. -/
private abbrev ttForm (g m n k : ℕ) := AbelianCover g → Matrix (Fin m) (Fin n) (Alt k (AbelianCover g))

private def ttEval (F : ttForm g m n k) (y : AbelianCover g)
    (v : Fin k → AbelianCover g) : Matrix (Fin m) (Fin n) ℂ :=
  fun a b => F y a b v

private def ttLeft (A : AbelianCover g → Matrix (Fin m) (Fin n) ℂ)
    (F : ttForm g n p k) : ttForm g m p k :=
  fun y a b => ∑ j : Fin n, A y a j • F y j b

private def ttRight (F : ttForm g m n k)
    (A : AbelianCover g → Matrix (Fin n) (Fin p) ℂ) : ttForm g m p k :=
  fun y a b => ∑ j : Fin n, A y j b • F y a j

private theorem ttEval_left
    (A : AbelianCover g → Matrix (Fin m) (Fin n) ℂ)
    (F : ttForm g n p k) (y : AbelianCover g) (v : Fin k → AbelianCover g) :
    ttEval (ttLeft A F) y v = A y * ttEval F y v := by
  ext a b
  simp [ttEval, ttLeft, Matrix.mul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]

private theorem ttEval_right
    (A : AbelianCover g → Matrix (Fin n) (Fin p) ℂ)
    (F : ttForm g m n k) (y : AbelianCover g) (v : Fin k → AbelianCover g) :
    ttEval (ttRight F A) y v = ttEval F y v * A y := by
  ext a b
  simp [ttEval, ttRight, Matrix.mul_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm]

private theorem ttForm_ext {F H : ttForm g m n k}
    (h : ∀ y v, ttEval F y v = ttEval H y v) : F=H := by
  funext y a b
  ext v
  exact congrArg (fun M : Matrix (Fin m) (Fin n) ℂ => M a b) (h y v)

private theorem ttLeft_assoc
    (A : AbelianCover g → Matrix (Fin m) (Fin n) ℂ)
    (B : AbelianCover g → Matrix (Fin n) (Fin p) ℂ)
    {r : ℕ} (F : ttForm g p r k) :
    ttLeft A (ttLeft B F) = ttLeft (fun y => A y * B y) F := by
  apply ttForm_ext
  intro y v
  simp only [ttEval_left, Matrix.mul_assoc]

private theorem ttRight_assoc
    {r : ℕ} (A : AbelianCover g → Matrix (Fin n) (Fin p) ℂ)
    (B : AbelianCover g → Matrix (Fin p) (Fin r) ℂ)
    (F : ttForm g m n k) :
    ttRight (ttRight F A) B = ttRight F (fun y => A y * B y) := by
  apply ttForm_ext
  intro y v
  simp only [ttEval_right, Matrix.mul_assoc]

private theorem ttLeft_right
    {r : ℕ} (A : AbelianCover g → Matrix (Fin m) (Fin n) ℂ)
    (B : AbelianCover g → Matrix (Fin p) (Fin r) ℂ)
    (F : ttForm g n p k) :
    ttLeft A (ttRight F B) = ttRight (ttLeft A F) B := by
  apply ttForm_ext
  intro y v
  simp only [ttEval_right, ttEval_left, Matrix.mul_assoc]

private def ttD (F : ttForm g m n k) : ttForm g m n (k+1) :=
  fun y a b => chartDbar (fun x => F x a b) y

private def ttSmoothOn (F : ttForm g m n k) (U : Set (AbelianCover g)) : Prop :=
  ∀ a b, ContDiffOn ℝ ∞ (fun y => F y a b) U

private def ttPure (F : ttForm g m n k) : Prop :=
  ∀ y a b, K (F y a b) = weight k 0 • F y a b

private theorem ttLeft_smoothOn
    (A : AbelianCover g → Matrix (Fin m) (Fin n) ℂ)
    (F : ttForm g n p k) (U : Set (AbelianCover g))
    (hA : ∀ a b, ContDiffOn ℝ ∞ (fun y => A y a b) U)
    (hF : ttSmoothOn F U) : ttSmoothOn (ttLeft A F) U := by
  intro a b
  exact ContDiffOn.sum (fun j _ => (hA a j).smul (hF j b))

private theorem ttRight_smoothOn
    (A : AbelianCover g → Matrix (Fin n) (Fin p) ℂ)
    (F : ttForm g m n k) (U : Set (AbelianCover g))
    (hA : ∀ a b, ContDiffOn ℝ ∞ (fun y => A y a b) U)
    (hF : ttSmoothOn F U) : ttSmoothOn (ttRight F A) U := by
  intro a b
  exact ContDiffOn.sum (fun j _ => (hA j b).smul (hF a j))

private theorem ttLeft_pure
    (A : AbelianCover g → Matrix (Fin m) (Fin n) ℂ)
    (F : ttForm g n p k) (hF : ttPure F) : ttPure (ttLeft A F) := by
  intro y a b
  simp only [ttLeft, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hF y j b]
  exact smul_comm (A y a j) (weight k 0) (F y j b)

private theorem ttRight_pure
    (A : AbelianCover g → Matrix (Fin n) (Fin p) ℂ)
    (F : ttForm g m n k) (hF : ttPure F) : ttPure (ttRight F A) := by
  intro y a b
  simp only [ttRight, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hF y a j]
  exact smul_comm (A y j b) (weight k 0) (F y a j)

/-- In a holomorphic frame, the smooth matrix gauge factors have zero
antiholomorphic derivative. This is the actual Fréchet derivative identity. -/
private theorem ttChartDbar_holo_smul
    {a : AbelianCover g → ℂ} {f : AbelianCover g → Alt k (AbelianCover g)}
    {x : AbelianCover g} (ha : DifferentiableAt ℂ a x)
    (hf : DifferentiableAt ℝ f x) :
    chartDbar (fun y => a y • f y) x = a x • chartDbar f x := by
  unfold chartDbar
  rw [fderiv_fun_smul (ha.restrictScalars ℝ) hf]
  have he : DerivativeTypes.minusPart
      (a x • fderiv ℝ f x + (fderiv ℝ a x).smulRight (f x)) =
      a x • DerivativeTypes.minusPart (fderiv ℝ f x) := by
    have hres := ha.hasFDerivAt.restrictScalars ℝ
    have hlin (v : AbelianCover g) :
        fderiv ℝ a x (Complex.I • v) = Complex.I * fderiv ℝ a x v := by
      rw [hres.fderiv]
      change fderiv ℂ a x (Complex.I • v)=Complex.I * fderiv ℂ a x v
      exact map_smul _ _ _
    apply ContinuousLinearMap.ext
    intro v
    simp only [DerivativeTypes.minusPart, smul_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Slots.J_apply,
      hlin]
    let c := fderiv ℝ a x v
    let u := fderiv ℝ f x v
    let w := fderiv ℝ f x (Complex.I • v)
    change (1/2:ℂ) • (a x • u + c • f x +
        Complex.I • (a x • w + (Complex.I * c) • f x)) =
      a x • ((1/2:ℂ) • (u + Complex.I • w))
    rw [smul_add Complex.I,smul_smul Complex.I (Complex.I*c),
      ←mul_assoc,Complex.I_mul_I,neg_one_mul,smul_comm Complex.I (a x)]
    have hneg : (-c) • f x = -(c • f x) := neg_smul c (f x)
    have hh : a x • u + c • f x + (a x • (Complex.I • w) + (-c) • f x) =
        a x • u+a x • (Complex.I • w) := by
      calc
        _ = a x • u + c • f x + (a x • (Complex.I • w) + -(c • f x)) :=
          congrArg (fun z : Alt k (AbelianCover g) => a x • u+c • f x+(a x • (Complex.I • w)+z)) hneg
        _ = _ := by abel
    calc
      _ = (1/2:ℂ) • (a x • u+a x • (Complex.I • w)) := congrArg (fun z : Alt k (AbelianCover g) => (1/2:ℂ) • z) hh
      _ = (1/2:ℂ) • (a x • (u+Complex.I • w)) :=
        congrArg (fun z : Alt k (AbelianCover g) => (1/2:ℂ) • z) (smul_add (a x) u (Complex.I • w)).symm
      _ = _ := smul_comm (1/2:ℂ) (a x) (u+Complex.I • w)
  rw [he]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private theorem ttD_left_holo
    (A : AbelianCover g → Matrix (Fin m) (Fin n) ℂ)
    (F : ttForm g n p k) (x : AbelianCover g)
    (hA : ∀ a b, DifferentiableAt ℂ (fun y => A y a b) x)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) x) :
    ttD (ttLeft A F) x = ttLeft A (ttD F) x := by
  apply Matrix.ext
  intro a b
  change chartDbar (fun y => ∑ j : Fin n, A y a j • F y j b) x =
    ∑ j : Fin n, A x a j • chartDbar (fun y => F y j b) x
  calc
    _ = ∑ j : Fin n, chartDbar (fun y => A y a j • F y j b) x :=
      chartDbar_finset_sum Finset.univ (fun j y => A y a j • F y j b)
        (fun j _ => ((hA a j).restrictScalars ℝ).smul (hF j b))
    _ = _ := Finset.sum_congr rfl fun j _ => ttChartDbar_holo_smul (hA a j) (hF j b)

private theorem ttD_right_holo
    (A : AbelianCover g → Matrix (Fin n) (Fin p) ℂ)
    (F : ttForm g m n k) (x : AbelianCover g)
    (hA : ∀ a b, DifferentiableAt ℂ (fun y => A y a b) x)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) x) :
    ttD (ttRight F A) x = ttRight (ttD F) A x := by
  apply Matrix.ext
  intro a b
  change chartDbar (fun y => ∑ j : Fin n, A y j b • F y a j) x =
    ∑ j : Fin n, A x j b • chartDbar (fun y => F y a j) x
  calc
    _ = ∑ j : Fin n, chartDbar (fun y => A y j b • F y a j) x :=
      chartDbar_finset_sum Finset.univ (fun j y => A y j b • F y a j)
        (fun j _ => ((hA j b).restrictScalars ℝ).smul (hF a j))
    _ = _ := Finset.sum_congr rfl fun j _ => ttChartDbar_holo_smul (hA j b) (hF a j)

end ActualMatrixForms

section ActualKernelFrames

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "L₃" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "pr" => ppavCoverProj g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "PV" => AbelianCover g

private def ttDisp (i : X) (y : PV) : L₃ := by
  classical
  exact if h : Q y ∈ ppavBaseSet hg i then
    ⟨pr y-ppavChartLift hg i (Q y), QuotientAddGroup.eq_iff_sub_mem.mp
      ((d5ChartLift_mk hg i (Q y) h).symm)⟩
  else 0

private theorem ttDisp_val (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    (ttDisp hg i y).val=pr y-ppavChartLift hg i (Q y) := by
  classical
  simp [ttDisp,hi]

private theorem ttDisp_lift (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ppavChartLift hg i (Q y)+(ttDisp hg i y).val=pr y := by
  rw [ttDisp_val hg i y hi]
  abel

private theorem ttQ_shift (l : L₀) (y : PV) : Q (y+l.val)=Q y := by
  change QuotientAddGroup.mk' (Submodule.toAddSubgroup L₀) (y+l.val)=_
  rw [map_add]
  change Q y + Q l.val=Q y
  rw [(QuotientAddGroup.eq_zero_iff l.val).mpr l.property,add_zero]

private theorem ttDisp_shift (i : X) (l : L₀) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttDisp hg i (y+l.val)=ttDisp hg i y+ppavProjL0 hg l := by
  apply Subtype.ext
  change (ttDisp hg i (y+l.val)).val=(ttDisp hg i y).val+(ppavProjL0 hg l).val
  rw [ttDisp_val hg i _ (by rwa [ttQ_shift l]),ttDisp_val hg i y hi,
    ttQ_shift l, map_add]
  change pr y+pr l.val-ppavChartLift hg i (Q y)=pr y-ppavChartLift hg i (Q y)+pr l.val
  abel

private theorem ttDisp_comp (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ppavDisp3 hg i j (Q y)+ttDisp hg j y=ttDisp hg i y := by
  apply Subtype.ext
  change (ppavDisp3 hg i j (Q y)).val+(ttDisp hg j y).val=(ttDisp hg i y).val
  rw [d5Disp3_val _ _ _ _ hi hj,ttDisp_val hg j y hj,ttDisp_val hg i y hi]
  abel

private theorem ttDisp_locallyConstant (i : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttDisp hg i=ᶠ[𝓝 y] fun _ => ttDisp hg i y := by
  let _ : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
  let _ : DiscreteTopology L₃ := (ppavPeriodData 3).fiberDiscrete 0
  let U := Q ⁻¹' ppavBaseSet hg i
  have hU : IsOpen U := (isOpen_ppavBaseSet hg i).preimage QuotientAddGroup.continuous_mk
  let f := fun z : PV => ppavChartLift hg i (Q z)
  have hf : ContinuousOn f U := by
    unfold f ppavChartLift
    apply (pr).continuous.comp_continuousOn
    exact (AppellHumbert.chart L₀ i).continuousOn.comp
      QuotientAddGroup.continuous_mk.continuousOn (fun _ hz => hz.1)
  have he := eventually_eq_add_of_lattice_displacement (L:=L₃) (f:=pr) (g:=f)
    hU (pr).continuous.continuousOn hf
    (fun z hz => by
      change pr z-ppavChartLift hg i (Q z) ∈ L₃
      rw [←ttDisp_val hg i z hz]
      exact (ttDisp hg i z).property)
    (show y∈U from hi)
  filter_upwards [he,hU.mem_nhds (show y∈U from hi)] with z hz hzi
  apply Subtype.ext
  rw [ttDisp_val hg i z hzi,ttDisp_val hg i y hi]
  change pr z-f z=pr y-f y
  rw [hz]
  abel

private theorem ttChartLift_holo (i : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ContDiffAt ℂ ∞ (fun z => ppavChartLift hg i (Q z)) y := by
  apply ((pr).contDiff.contDiffAt.sub contDiffAt_const : ContDiffAt ℂ ∞
    (fun z : PV => pr z-(ttDisp hg i y).val) y).congr_of_eventuallyEq
  have hU := (isOpen_ppavBaseSet hg i).preimage
    (show Continuous Q from QuotientAddGroup.continuous_mk)
  filter_upwards [ttDisp_locallyConstant hg i y hi,hU.mem_nhds hi] with z hz hzi
  rw [←hz,ttDisp_val hg i z hzi]
  abel

/-- Holomorphic Cramer inclusion and left inverse on the actual covering
charts, in arbitrary dimension (the six equations use the first three
coordinates). -/
private def ttB (i : X) (y : PV) : Matrix (Fin 10) (Fin 4) ℂ :=
  ppavJTilde10 (ttDisp hg i y) (ppavChartLift hg i (Q y)) *
    ppavLocalFrame (ppavChartCenter hg i) (ppavChartLift hg i (Q y))

private def ttA (i : X) (y : PV) : Matrix (Fin 4) (Fin 10) ℂ :=
  ppavBotProj (ppavChartCenter hg i) * ppavJTilde10 (-ttDisp hg i y) (pr y)

private def ttG (y : PV) : Matrix (Fin 6) (Fin 10) ℂ := ppavG0 (ppavZCoord (pr y))
private def ttR (y : PV) : Matrix (Fin 10) (Fin 6) ℂ := ppavRightInv (pr y)
private def ttP (y : PV) : Matrix (Fin 10) (Fin 10) ℂ := ppavKerProj (pr y)

private theorem ttAB (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttA hg i y*ttB hg i y=1 := by
  have he : ppavJTilde10 (-ttDisp hg i y) (pr y) *
      ppavJTilde10 (ttDisp hg i y) (ppavChartLift hg i (Q y))=1 := by
    rw [←ttDisp_lift hg i y hi,ppavJTilde10_add,add_neg_cancel,ppavJTilde10_zero]
  unfold ttA ttB
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (ppavJTilde10 _ _),he,Matrix.one_mul]
  exact ppavBotProj_mul_localFrame (y₀:=ppavChartCenter hg i)
    (y:=ppavChartLift hg i (Q y)) hi.2

private theorem ttGB (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttG hg y*ttB hg i y=0 := by
  unfold ttG ttB
  rw [←Matrix.mul_assoc,←ttDisp_lift hg i y hi,ppavG0_intertwine,Matrix.mul_assoc]
  rw [ppavG0_mul_localFrame (y₀:=ppavChartCenter hg i)
    (y:=ppavChartLift hg i (Q y)) hi.2,Matrix.mul_zero]

private theorem ttPB (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttP hg y*ttB hg i y=ttB hg i y :=
  ppavKerProj_mul_of_ker (ttGB hg i y hi)

private theorem ttBAP (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttB hg i y*ttA hg i y*ttP hg y=ttP hg y := by
  let z := ppavChartLift hg i (Q y)
  let l := ttDisp hg i y
  have hz : z+l.val=pr y := ttDisp_lift hg i y hi
  have hJ : ppavJTilde10 l z*ppavJTilde10 (-l) (pr y)=1 := by
    have hh := ppavJTilde10_add (-l) l (pr y)
    have hz' : pr y+(-l).val=z := by change pr y-l.val=z; rw [←hz]; abel
    rw [hz',neg_add_cancel,ppavJTilde10_zero] at hh
    exact hh
  have hP : ttP hg y * ppavJTilde10 l z = ppavJTilde10 l z * ppavKerProj z := by
    unfold ttP
    rw [←hz]
    exact ppavKerProj_intertwine l z
  have hP' : ppavJTilde10 (-l) (pr y)*ttP hg y =
      ppavKerProj z*ppavJTilde10 (-l) (pr y) := by
    have hz' : pr y+(-l).val=z := by change pr y-l.val=z; rw [←hz]; abel
    have h := ppavKerProj_intertwine (-l) (pr y)
    rw [hz'] at h
    exact h.symm
  change ppavJTilde10 l z*ppavLocalFrame (ppavChartCenter hg i) z *
    (ppavBotProj (ppavChartCenter hg i)*ppavJTilde10 (-l) (pr y)) * ttP hg y=_
  simp only [Matrix.mul_assoc]
  rw [hP']
  calc
    _ = ppavJTilde10 l z *
        ((ppavLocalFrame (ppavChartCenter hg i) z *
          (ppavBotProj (ppavChartCenter hg i)*ppavKerProj z)) *
          ppavJTilde10 (-l) (pr y)) := by simp only [Matrix.mul_assoc]
    _ = ppavJTilde10 l z*(ppavKerProj z*ppavJTilde10 (-l) (pr y)) := by
      rw [ppavLocalFrame_mul_botProj_mul (y₀:=ppavChartCenter hg i) (y:=z) hi.2 (ppavG0_mul_kerProj z)]
    _ = (ttP hg y*ppavJTilde10 l z)*ppavJTilde10 (-l) (pr y) := by rw [hP,Matrix.mul_assoc]
    _ = ttP hg y := by rw [Matrix.mul_assoc,hJ,Matrix.mul_one]

private theorem ttB_holo (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i)
    (a : Fin 10) (b : Fin 4) :
    ContDiffAt ℂ ∞ (fun z => ttB hg i z a b) y := by
  let J := fun z : PV => ppavJTilde10 (ttDisp hg i y) (ppavChartLift hg i (Q z))
  let B := fun z : PV => ppavLocalFrame (ppavChartCenter hg i) (ppavChartLift hg i (Q z))
  have hL := ttChartLift_holo hg i y hi
  have hJ (r : Fin 10) (s : Fin 10) : ContDiffAt ℂ ∞ (fun z => J z r s) y :=
    (contDiff_ppavJTilde10_entry (ttDisp hg i y) r s).contDiffAt.comp y hL
  have hB (r : Fin 10) (s : Fin 4) : ContDiffAt ℂ ∞ (fun z => B z r s) y := by
    have hh : ContDiffAt ℂ ∞ (fun w : AbelianCover 3 => ppavLocalFrame (ppavChartCenter hg i) w r s)
        (ppavChartLift hg i (Q y)) :=
      contDiffAt_ppavLocalFrame_entry (y₀:=ppavChartCenter hg i) (y:=ppavChartLift hg i (Q y)) hi.2 r s
    change ContDiffAt ℂ ∞ ((fun w : AbelianCover 3 => ppavLocalFrame (ppavChartCenter hg i) w r s) ∘
      (fun z : PV => ppavChartLift hg i (Q z))) y
    exact hh.comp y hL
  have hJB : ContDiffAt ℂ ∞ (fun z=> (J z*B z) a b) y := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum (fun j _ => (hJ a j).mul (hB j b))
  apply hJB.congr_of_eventuallyEq
  filter_upwards [ttDisp_locallyConstant hg i y hi] with z hz
  simp [ttB,J,B,hz]

private theorem ttA_holo (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i)
    (a : Fin 4) (b : Fin 10) :
    ContDiffAt ℂ ∞ (fun z => ttA hg i z a b) y := by
  let J := fun z : PV => ppavJTilde10 (-ttDisp hg i y) (pr z)
  have hJ (r : Fin 10) (s : Fin 10) : ContDiffAt ℂ ∞ (fun z => J z r s) y :=
    ((contDiff_ppavJTilde10_entry (-ttDisp hg i y) r s).comp (pr).contDiff).contDiffAt
  have hAJ : ContDiffAt ℂ ∞ (fun z => (ppavBotProj (ppavChartCenter hg i)*J z) a b) y := by
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum (fun j _ => contDiffAt_const.mul (hJ j b))
  apply hAJ.congr_of_eventuallyEq
  filter_upwards [ttDisp_locallyConstant hg i y hi] with z hz
  simp [ttA,J,hz]

private theorem ttNativeTransition (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ppavNativeTransitionMatrix L₀ E i j y =
      ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg j)
        (ppavDisp3 hg i j (Q y)) (ppavChartLift hg i (Q y)) := by
  unfold ppavNativeTransitionMatrix
  ext a b
  rw [LinearMap.toMatrix'_apply]
  have he := congrArg (fun v : Fin 4→ℂ=>v a)
    (VectorBundleCore.trivializationAt_coordChange_eq (ppavBundleCore g hg) ⟨hi,hj⟩ (Pi.single b 1))
  change (trivializationAt (Fin 4→ℂ) E i).coordChangeL ℂ
      (trivializationAt (Fin 4→ℂ) E j) (Q y) (Pi.single b 1) a =
    (ppavMatrixToCLM4 (ppavTransitionMat (ppavChartCenter hg i) (ppavChartCenter hg j)
      (ppavDisp3 hg i j (Q y)) (ppavChartLift hg i (Q y))) (Pi.single b 1)) a at he
  change (trivializationAt (Fin 4→ℂ) E i).coordChangeL ℂ
      (trivializationAt (Fin 4→ℂ) E j) (Q y) (Pi.single b 1) a = _
  refine he.trans ?_
  rw [ppavMatrixToCLM4_apply]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem ttB_transition (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ttB hg j y*ppavNativeTransitionMatrix L₀ E i j y=ttB hg i y := by
  let zi:=ppavChartLift hg i (Q y)
  let zj:=ppavChartLift hg j (Q y)
  let l:=ppavDisp3 hg i j (Q y)
  have hz : zi+l.val=zj := by dsimp [zi,zj,l]; rw [d5Disp3_val _ _ _ _ hi hj]; abel
  have hker : ppavG0 (ppavZCoord zj)*
      (ppavJTilde10 l zi*ppavLocalFrame (ppavChartCenter hg i) zi)=0 := by
    rw [←hz,←Matrix.mul_assoc,ppavG0_intertwine,Matrix.mul_assoc,
      ppavG0_mul_localFrame (y₀:=ppavChartCenter hg i) (y:=zi) hi.2,Matrix.mul_zero]
  rw [ttNativeTransition hg i j y hi hj]
  change (ppavJTilde10 (ttDisp hg j y) zj*ppavLocalFrame (ppavChartCenter hg j) zj)*
      (ppavBotProj (ppavChartCenter hg j)*ppavJTilde10 l zi*
        ppavLocalFrame (ppavChartCenter hg i) zi)=_
  simp only [Matrix.mul_assoc]
  rw [ppavLocalFrame_mul_botProj_mul (y₀:=ppavChartCenter hg j) (y:=zj) hj.2 hker]
  rw [←Matrix.mul_assoc,←hz,ppavJTilde10_add,ttDisp_comp hg i j y hi hj]
  rfl

private theorem ttA_transition (i j : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ppavNativeTransitionMatrix L₀ E i j y*ttA hg i y*ttP hg y=ttA hg j y*ttP hg y := by
  calc
    _ = (ttA hg j y*ttB hg j y)*
        (ppavNativeTransitionMatrix L₀ E i j y*ttA hg i y*ttP hg y) := by
      rw [ttAB hg j y hj,Matrix.one_mul]
    _ = ttA hg j y*((ttB hg j y*ppavNativeTransitionMatrix L₀ E i j y)*
        ttA hg i y*ttP hg y) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [ttB_transition hg i j y hi hj,ttBAP hg i y hi]

private theorem ttB_deck (i : X) (y : PV) (l : L₀)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttB hg i (y+l.val)= (ppavCocycle10 hg).J l y*ttB hg i y := by
  unfold ttB
  rw [ttDisp_shift hg i l y hi,ttQ_shift l]
  rw [←ppavJTilde10_add,ttDisp_lift hg i y hi]
  simp only [ppavCocycle10,Matrix.mul_assoc]

private theorem ttA_deck (i : X) (y : PV) (l : L₀)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttA hg i (y+l.val)*(ppavCocycle10 hg).J l y=ttA hg i y := by
  unfold ttA
  rw [ttDisp_shift hg i l y hi,map_add]
  change (ppavBotProj (ppavChartCenter hg i)*
      ppavJTilde10 (-(ttDisp hg i y+ppavProjL0 hg l))
        (pr y+(ppavProjL0 hg l).val))*
      ppavJTilde10 (ppavProjL0 hg l) (pr y)=_
  rw [Matrix.mul_assoc,ppavJTilde10_add]
  congr 2
  abel

end ActualKernelFrames

section NativeFormTransport

variable {g : ℕ} (hg : 3 ≤ g)
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "PV" => AbelianCover g

local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0

private def ttNativeAt {k : ℕ} (η : RawEndForm L₀ E k) (i : X) : ttForm g 4 4 k :=
  fun y a b => entryAlt L₀ E i a b η y

private theorem ttNativeAt_eval {k : ℕ} (η : RawEndForm L₀ E k) (i : X)
    (y : PV) (v : Fin k → PV) :
    ttEval (ttNativeAt hg η i) y v = nativeEndMatrix L₀ E i (Q y) (η (Q y) v) := by
  ext a b
  rw [nativeEndMatrix_apply]
  rfl

private theorem ttNativeAt_change {k : ℕ} (η : RawEndForm L₀ E k) (i j : X)
    (y : PV) (v : Fin k → PV)
    (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ttEval (ttNativeAt hg η i) y v =
      ppavNativeTransitionMatrix L₀ E j i y *
        ttEval (ttNativeAt hg η j) y v * ppavNativeTransitionMatrix L₀ E i j y := by
  rw [ttNativeAt_eval,ttNativeAt_eval,
    ppavNativeTransitionMatrix_at L₀ E j i y hj hi,
    ppavNativeTransitionMatrix_at L₀ E i j y hi hj]
  unfold nativeEndMatrix
  dsimp
  simp only [←LinearMap.toMatrix'_comp]
  congr 1
  ext u a
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    (trivializationAt (Fin 4→ℂ) E j).symmL_continuousLinearMapAt hj]

private theorem ttNativeAt_period {k : ℕ} (η : RawEndForm L₀ E k) (i : X)
    (y : PV) (l : L₀) :
    ttNativeAt hg η i (y+l.val)=ttNativeAt hg η i y := by
  ext a b v
  simp only [ttNativeAt,entryAlt,altOfLinear,ContinuousAlternatingMap.coe_mk,
     ]
  rw [ttQ_shift l]

private theorem ttNativeAt_smoothOn {k : ℕ} {η : RawEndForm L₀ E k}
    (hη : rawEndSmoothPure L₀ E 0 η) (i : X) :
    ttSmoothOn (ttNativeAt hg η i) (Q ⁻¹' ppavBaseSet hg i) :=
  hη.1 i

private theorem ttNativeAt_pure {k : ℕ} {η : RawEndForm L₀ E k}
    (hη : rawEndSmoothPure L₀ E 0 η) (i : X) :
    ttPure (ttNativeAt hg η i) :=
  fun y a b => entryAlt_rawWeight L₀ E hη i a b y

private def ttDeck {m n k : ℕ}
    (Jm : L₀ → PV → Matrix (Fin m) (Fin m) ℂ)
    (Jn : L₀ → PV → Matrix (Fin n) (Fin n) ℂ)
    (F : ttForm g m n k) : Prop :=
  ∀ y (l : L₀) (v : Fin k → PV),
    ttEval F (y+l.val) v * Jn l y = Jm l y * ttEval F y v

private def ttLiftAt {k : ℕ} (η : RawEndForm L₀ E k) (i : X) : ttForm g 10 10 k :=
  ttRight (ttRight (ttLeft (ttB hg i) (ttNativeAt hg η i)) (ttA hg i)) (ttP hg)

private def ttLift {k : ℕ} (η : RawEndForm L₀ E k) : ttForm g 10 10 k :=
  fun y => ttLiftAt hg η (Q y) y

private theorem ttLiftAt_change {k : ℕ} (η : RawEndForm L₀ E k) (i j : X)
    (y : PV) (hi : Q y ∈ ppavBaseSet hg i) (hj : Q y ∈ ppavBaseSet hg j) :
    ttLiftAt hg η i y=ttLiftAt hg η j y := by
  ext a b v
  have h : ttEval (ttLiftAt hg η i) y v=ttEval (ttLiftAt hg η j) y v := by
    simp only [ttLiftAt,ttEval_left,ttEval_right]
    rw [ttNativeAt_change hg η i j y v hi hj]
    calc
      _ = (ttB hg i y*ppavNativeTransitionMatrix L₀ E j i y)*
          ttEval (ttNativeAt hg η j) y v*
          (ppavNativeTransitionMatrix L₀ E i j y*ttA hg i y*ttP hg y) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [ttB_transition hg j i y hj hi,ttA_transition hg i j y hi hj]
                  simp only [Matrix.mul_assoc]
  exact congrArg (fun M : Matrix (Fin 10) (Fin 10) ℂ => M a b) h

private theorem ttLift_local {k : ℕ} (η : RawEndForm L₀ E k) (i : X) (y : PV)
    (hi : Q y ∈ ppavBaseSet hg i) :
    ttLift hg η y=ttLiftAt hg η i y :=
  ttLiftAt_change hg η (Q y) i y (self_mem_ppavBaseSet hg _) hi

private theorem ttLift_pure {k : ℕ} {η : RawEndForm L₀ E k}
    (hη : rawEndSmoothPure L₀ E 0 η) : ttPure (ttLift hg η) := by
  intro y a b
  exact ttRight_pure (ttP hg) _ (ttRight_pure (ttA hg (Q y)) _
    (ttLeft_pure (ttB hg (Q y)) _ (ttNativeAt_pure hg hη _))) y a b

private theorem ttLift_smooth {k : ℕ} {η : RawEndForm L₀ E k}
    (hη : rawEndSmoothPure L₀ E 0 η) (a b : Fin 10) :
    ContDiff ℝ ∞ (fun y => ttLift hg η y a b) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let i := Q y
  let U := Q ⁻¹' ppavBaseSet hg i
  have hU : IsOpen U := (isOpen_ppavBaseSet hg i).preimage QuotientAddGroup.continuous_mk
  have hy : y ∈ U := self_mem_ppavBaseSet hg _
  have hA : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttA hg i z a b) U := by
    intro a b z hz
    exact ((ttA_holo hg i z hz a b).restrict_scalars ℝ).contDiffWithinAt
  have hB : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttB hg i z a b) U := by
    intro a b z hz
    exact ((ttB_holo hg i z hz a b).restrict_scalars ℝ).contDiffWithinAt
  have hP : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttP hg z a b) U :=
    fun a b => ((contDiff_ppavKerProj_entry a b).comp
      ((ppavCoverProj g hg).contDiff.restrict_scalars ℝ)).contDiffOn
  have h := ttRight_smoothOn (ttP hg) _ U hP
    (ttRight_smoothOn (ttA hg i) _ U hA
      (ttLeft_smoothOn (ttB hg i) _ U hB (ttNativeAt_smoothOn hg hη i)))
  apply ((h a b).contDiffAt (hU.mem_nhds hy)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hy] with z hz
  rw [ttLift_local hg η i z hz]
  rfl

private theorem ttLift_eval_local {k : ℕ} (η : RawEndForm L₀ E k) (i : X) (y : PV)
    (v : Fin k → PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttEval (ttLift hg η) y v=ttB hg i y*ttEval (ttNativeAt hg η i) y v*ttA hg i y*ttP hg y := by
  have he := congrArg (fun M : Matrix (Fin 10) (Fin 10) (Alt k PV)=>
    (fun a b=>M a b v : Matrix (Fin 10) (Fin 10) ℂ)) (ttLift_local hg η i y hi)
  change ttEval (ttLift hg η) y v=ttEval (ttLiftAt hg η i) y v at he
  calc
    _ = ttEval (ttLiftAt hg η i) y v := he
    _ = _ := by simp only [ttLiftAt,ttEval_right,ttEval_left]

private theorem ttLift_deck {k : ℕ} (η : RawEndForm L₀ E k) :
    ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J (ttLift hg η) := by
  intro y l v
  let i := Q y
  have hi : Q y ∈ ppavBaseSet hg i := self_mem_ppavBaseSet hg _
  have hshift : Q (y+l.val) ∈ ppavBaseSet hg i := by rwa [ttQ_shift l]
  change ttEval (ttLift hg η) (y+l.val) v*(ppavCocycle10 hg).J l y =
    (ppavCocycle10 hg).J l y*ttEval (ttLift hg η) y v
  rw [ttLift_eval_local hg η i _ v hshift,ttLift_eval_local hg η i y v hi,
    ttB_deck hg i y l hi]
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt k PV)=>
    (fun a b=>M a b v : Matrix (Fin 4) (Fin 4) ℂ)) (ttNativeAt_period hg η i y l)
  change ttEval (ttNativeAt hg η i) (y+l.val) v=ttEval (ttNativeAt hg η i) y v at he
  rw [he]
  have hP : ttP hg (y+l.val)*(ppavCocycle10 hg).J l y =
      (ppavCocycle10 hg).J l y*ttP hg y := by
    unfold ttP
    change ppavKerProj (ppavCoverProj g hg (y+l.val)) *
      ppavJTilde10 (ppavProjL0 hg l) (ppavCoverProj g hg y)=_
    rw [map_add]
    exact ppavKerProj_intertwine (ppavProjL0 hg l) (ppavCoverProj g hg y)
  calc
    _ = (ppavCocycle10 hg).J l y*ttB hg i y*
        ttEval (ttNativeAt hg η i) y v*
        (ttA hg i (y+l.val)*(ttP hg (y+l.val)*(ppavCocycle10 hg).J l y)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP,←Matrix.mul_assoc (ttA hg i (y+l.val)),ttA_deck hg i y l hi]
                simp only [Matrix.mul_assoc]

private theorem ttLift_kernel {k : ℕ} (η : RawEndForm L₀ E k) (y : PV) (v : Fin k → PV) :
    ttP hg y * ttEval (ttLift hg η) y v = ttEval (ttLift hg η) y v ∧
    ttEval (ttLift hg η) y v * ttP hg y = ttEval (ttLift hg η) y v := by
  have hi := self_mem_ppavBaseSet hg (Q y)
  have hp : ttP hg y*ttP hg y=ttP hg y :=
    ppavKerProj_mul_of_ker (ppavG0_mul_kerProj (ppavCoverProj g hg y))
  rw [ttLift_eval_local hg η (Q y) y v hi]
  constructor
  · simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (ttP hg y),ttPB hg (Q y) y hi]
  · rw [Matrix.mul_assoc (ttB hg (Q y) y*ttEval (ttNativeAt hg η (Q y)) y v*
      ttA hg (Q y) y),hp]


/-- Restriction of a true equivariant matrix form to the genuine rank-four
kernel, evaluated back in the frozen native bundle, with no abstract Ext
substitute. The deck calculation below proves independence of the lift. -/
private def ttDescend {k : ℕ} (F : ttForm g 10 10 k) : RawEndForm L₀ E k :=
  fun x => ∑ a : Fin 4, ∑ b : Fin 4,
    (elemEndLM L₀ E x a b).compAlternatingMap
      ((ttRight (ttLeft (ttA hg x) F) (ttB hg x)) (Quotient.out x) a b).toAlternatingMap

private theorem ttDescend_center {k : ℕ} (F : ttForm g 10 10 k) (x : X)
    (v : Fin k → PV) :
    nativeEndMatrix L₀ E x x (ttDescend hg F x v) =
      ttA hg x (Quotient.out x)*ttEval F (Quotient.out x) v*ttB hg x (Quotient.out x) := by
  ext a b
  rw [nativeEndMatrix_apply]
  unfold ttDescend
  simp only [sum_apply,map_sum,LinearMap.compAlternatingMap_apply,
    elemEndLM_entry]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [and_self,eq_self,ite_true]
      change ttEval (ttRight (ttLeft (ttA hg x) F) (ttB hg x)) (Quotient.out x) v a b = _
      rw [ttEval_right,ttEval_left]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

private theorem ttDescend_at_lift {k : ℕ} (F : ttForm g 10 10 k)
    (hF : ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J F)
    (y : PV) (v : Fin k → PV) :
    nativeEndMatrix L₀ E (Q y) (Q y) (ttDescend hg F (Q y) v) =
      ttA hg (Q y) y*ttEval F y v*ttB hg (Q y) y := by
  let x := Q y
  let z := Quotient.out x
  have hz : Q z=x := Quotient.out_eq x
  let l : L₀ := ⟨z-y,QuotientAddGroup.eq_iff_sub_mem.mp hz⟩
  have hzy : y+l.val=z := by dsimp [l]; abel
  have hi : Q y ∈ ppavBaseSet hg x := self_mem_ppavBaseSet hg x
  rw [ttDescend_center]
  change ttA hg x z*ttEval F z v*ttB hg x z = _
  rw [←hzy,ttB_deck hg x y l hi]
  calc
    _ = ttA hg x (y+l.val)*
      ((ttEval F (y+l.val) v*(ppavCocycle10 hg).J l y)*ttB hg x y) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hF y l v]
      calc
        _ = (ttA hg x (y+l.val)*(ppavCocycle10 hg).J l y)*ttEval F y v*ttB hg x y := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [ttA_deck hg x y l hi]

private theorem ttDescend_local {k : ℕ} (F : ttForm g 10 10 k)
    (hF : ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J F)
    (hker : ∀ y v, ttP hg y*ttEval F y v=ttEval F y v)
    (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttNativeAt hg (ttDescend hg F) i y =
      ttRight (ttLeft (ttA hg i) F) (ttB hg i) y := by
  ext a b v
  let x := Q y
  have hx : Q y ∈ ppavBaseSet hg x := self_mem_ppavBaseSet hg x
  have h := ttNativeAt_change hg (ttDescend hg F) i x y v hi hx
  have hxE : ttEval (ttNativeAt hg (ttDescend hg F) x) y v =
      ttA hg x y*ttEval F y v*ttB hg x y :=
    (ttNativeAt_eval hg (ttDescend hg F) x y v).trans (ttDescend_at_lift hg F hF y v)
  rw [hxE] at h
  have hT : ppavNativeTransitionMatrix L₀ E x i y*ttA hg x y*ttP hg y =
      ttA hg i y*ttP hg y := ttA_transition hg x i y hx hi
  have hB := ttB_transition hg i x y hi hx
  have he : ttEval (ttNativeAt hg (ttDescend hg F) i) y v =
      ttA hg i y*ttEval F y v*ttB hg i y := by
    rw [h,←hker y v]
    calc
      _ = (ppavNativeTransitionMatrix L₀ E x i y*ttA hg x y*ttP hg y)*
          ttEval F y v*(ttB hg x y*ppavNativeTransitionMatrix L₀ E i x y) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT,hB,Matrix.mul_assoc (ttA hg i y),hker]
  rw [←ttEval_left,←ttEval_right] at he
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M a b) he

private theorem ttDescend_smoothPure {k : ℕ} (F : ttForm g 10 10 k)
    (hF : ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J F)
    (hker : ∀ y v, ttP hg y*ttEval F y v=ttEval F y v)
    (hs : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b))
    (hp : ttPure F) : rawEndSmoothPure L₀ E 0 (ttDescend hg F) := by
  constructor
  · intro i a b
    let U := Q ⁻¹' ppavBaseSet hg i
    have hA : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttA hg i z a b) U := by
      intro a b z hz
      exact ((ttA_holo hg i z hz a b).restrict_scalars ℝ).contDiffWithinAt
    have hB : ∀ a b, ContDiffOn ℝ ∞ (fun z=>ttB hg i z a b) U := by
      intro a b z hz
      exact ((ttB_holo hg i z hz a b).restrict_scalars ℝ).contDiffWithinAt
    have h := ttRight_smoothOn (ttB hg i) _ U hB
      (ttLeft_smoothOn (ttA hg i) _ U hA (fun a b => (hs a b).contDiffOn))
    apply (h a b).congr
    intro y hy
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt k PV)=>M a b)
      (ttDescend_local hg F hF hker i y hy)
  · intro x v t
    let y := Quotient.out x
    have hy : Q y=x := Quotient.out_eq x
    have h := ttRight_pure (ttB hg x) _ (ttLeft_pure (ttA hg x) F hp)
    apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ x)
    ext a b
    have h' := (hodgeWeight_iff_rotationCharacter _ 0).1 (h y a b) v t
    have hcenter (u : Fin k → PV) :
        nativeEndMatrix L₀ E x x (ttDescend hg F x u) a b =
          ttRight (ttLeft (ttA hg x) F) (ttB hg x) y a b u := by
      have hc := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M a b)
        (ttDescend_center hg F x u)
      have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M a b)
        (ttEval_right (ttB hg x) (ttLeft (ttA hg x) F) y u)
      rw [ttEval_left] at he
      exact hc.trans he.symm
    rw [hcenter]
    have hsmul (c : ℂ) (T : E x →ₗ[ℂ] E x) :
        nativeEndMatrix L₀ E x x (c • T) a b =
          c * nativeEndMatrix L₀ E x x T a b := by
      simp only [nativeEndMatrix_apply L₀ E, trivEntryLM, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.smul_apply, _root_.map_smul, Pi.smul_apply,
        smul_eq_mul]
    rw [hsmul,hcenter]
    exact h'

/-- The two directions are actual inverses on the native forms. -/
private theorem ttDescend_lift {k : ℕ} (η : RawEndForm L₀ E k) :
    ttDescend hg (ttLift hg η)=η := by
  funext x
  apply AlternatingMap.ext
  intro v
  apply nativeEndMatrix_injective L₀ E (mem_baseSet_trivializationAt _ _ x)
  let y := Quotient.out x
  have hy : Q y=x := Quotient.out_eq x
  have hi : Q y ∈ ppavBaseSet hg x := by rw [hy]; exact self_mem_ppavBaseSet hg _
  rw [ttDescend_center]
  change ttA hg x y*ttEval (ttLift hg η) y v*ttB hg x y=_
  have hl := ttLift_local hg η x y hi
  have he := congrArg (fun F : Matrix (Fin 10) (Fin 10) (Alt k PV)=>
    (fun a b => F a b v : Matrix (Fin 10) (Fin 10) ℂ)) hl
  change ttEval (ttLift hg η) y v=ttEval (ttLiftAt hg η x) y v at he
  rw [he]
  simp only [ttLiftAt,ttEval_left,ttEval_right]
  calc
    _ = (ttA hg x y*ttB hg x y)*ttEval (ttNativeAt hg η x) y v*
      (ttA hg x y*(ttP hg y*ttB hg x y)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [ttAB hg x y hi,ttPB hg x y hi,ttAB hg x y hi,Matrix.one_mul,
                    Matrix.mul_one,ttNativeAt_eval,hy]

private theorem ttNativeAt_D_period {k : ℕ} (η : RawEndForm L₀ E k)
    (i : X) (y : PV) (l : L₀) :
    ttD (ttNativeAt hg η i) (y+l.val)=ttD (ttNativeAt hg η i) y := by
  ext a b
  unfold ttD chartDbar
  have hfun : (fun z : PV=>ttNativeAt hg η i (z+l.val) a b)=
      fun z=>ttNativeAt hg η i z a b := by
    funext z
    rw [ttNativeAt_period hg η i z l]
  rw [←fderiv_comp_add_right,hfun]

private theorem ttNativeAt_D_center {q : ℕ} (η : BundleEndPureForm L₀ E 0 q)
    (y : PV) (x : X) (hy : Q y=x) :
    ttNativeAt hg (bundleEndDolbeaultD L₀ E 0 q η) x y =
      ttD (ttNativeAt hg η.val x) y := by
  let z := Quotient.out x
  have hz : Q z=x := Quotient.out_eq x
  let l : L₀ := ⟨z-y,QuotientAddGroup.eq_iff_sub_mem.mp (hz.trans hy.symm)⟩
  have hzy : y+l.val=z := by dsimp [l]; abel
  have hper := ttNativeAt_D_period hg η.val x y l
  rw [hzy] at hper
  rw [←hper]
  ext a b v
  change (entryAlt L₀ E x a b (bundleEndDolbeaultD L₀ E 0 q η) y) v=_
  change trivEntryLM L₀ E x (Q y) a b (bundleEndDolbeaultD L₀ E 0 q η (Q y) v)=_
  rw [hy,bundleEndD_entry_center]
  rfl

private theorem ttNativeAt_D {q : ℕ} (η : BundleEndPureForm L₀ E 0 q)
    (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttNativeAt hg (bundleEndDolbeaultD L₀ E 0 q η) i y =
      ttD (ttNativeAt hg η.val i) y := by
  let x := Q y
  let U := Q ⁻¹' ppavBaseSet hg i ∩ Q ⁻¹' ppavBaseSet hg x
  have hx : Q y ∈ ppavBaseSet hg x := self_mem_ppavBaseSet hg x
  have hU : IsOpen U := ((isOpen_ppavBaseSet hg i).preimage
    QuotientAddGroup.continuous_mk).inter ((isOpen_ppavBaseSet hg x).preimage
    QuotientAddGroup.continuous_mk)
  have hy : y ∈ U := ⟨hi,hx⟩
  let A := ppavNativeTransitionMatrix L₀ E x i
  let B := ppavNativeTransitionMatrix L₀ E i x
  let F := ttNativeAt hg η.val x
  have hA (a b : Fin 4) : DifferentiableAt ℂ (fun z=>A z a b) y :=
    differentiableAt_pi.mp (differentiableAt_pi.mp
      (ppavNativeTransition_holomorphic hg x i y hx hi) a) b
  have hB (a b : Fin 4) : DifferentiableAt ℂ (fun z=>B z a b) y :=
    differentiableAt_pi.mp (differentiableAt_pi.mp
      (ppavNativeTransition_holomorphic hg i x y hi hx) a) b
  have hF (a b : Fin 4) : DifferentiableAt ℝ (fun z=>F z a b) y :=
    ((η.property.1 x a b).contDiffAt
      (((isOpen_ppavBaseSet hg x).preimage QuotientAddGroup.continuous_mk).mem_nhds hx)).differentiableAt (by simp)
  have hL (a b : Fin 4) : DifferentiableAt ℝ (fun z=>ttLeft A F z a b) y :=
    DifferentiableAt.fun_sum (fun j _ => ((hA a j).restrictScalars ℝ).smul (hF j b))
  have hloc {k : ℕ} (ξ : RawEndForm L₀ E k) (z : PV) (hz : z∈U) :
      ttNativeAt hg ξ i z =
        ttRight (ttLeft A (ttNativeAt hg ξ x)) B z := by
    ext a b v
    have he := ttNativeAt_change hg ξ i x z v hz.1 hz.2
    change _ = A z*ttEval (ttNativeAt hg ξ x) z v*B z at he
    rw [←ttEval_left,←ttEval_right] at he
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M a b) he
  have he : ttD (ttNativeAt hg η.val i) y=ttD (ttRight (ttLeft A F) B) y := by
    apply Matrix.ext
    intro a b
    apply chartDbar_congr
    filter_upwards [hU.mem_nhds hy] with z hz
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt (0+q) PV)=>M a b) (hloc η.val z hz)
  rw [he,ttD_right_holo B (ttLeft A F) y hB hL]
  have hdir := ttD_left_holo A F y hA hF
  rw [hloc (bundleEndDolbeaultD L₀ E 0 q η) y hy]
  have hc := ttNativeAt_D_center hg η y x rfl
  have hleft : ttLeft A (ttNativeAt hg (bundleEndDolbeaultD L₀ E 0 q η) x) y =
      ttD (ttLeft A F) y := by
    rw [hdir]
    apply Matrix.ext
    intro a b
    exact congrArg (fun H : Matrix (Fin 4) (Fin 4) (Alt ((0+q)+1) PV)=>
      ∑ j : Fin 4, A y a j • H j b) hc
  apply Matrix.ext
  intro a b
  exact congrArg (fun H : Matrix (Fin 4) (Fin 4) (Alt ((0+q)+1) PV)=>
    ∑ j : Fin 4, B y j b • H a j) hleft


/-- On the actual affine-cover matrices, native restriction commutes
with the Dolbeault operator in every degree. Only the restriction of the
derivative on the kernel is needed; differentiation of the ambient smooth
projector is not discarded. -/
private theorem ttDescend_D_local {q : ℕ} (F : ttForm g 10 10 (0+q))
    (hF : ttDeck (ppavCocycle10 hg).J (ppavCocycle10 hg).J F)
    (hker : ∀ y v, ttP hg y*ttEval F y v=ttEval F y v)
    (hs : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b)) (hp : ttPure F)
    (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    let η : BundleEndPureForm L₀ E 0 q :=
      ⟨ttDescend hg F,ttDescend_smoothPure hg F hF hker hs hp⟩
    ttNativeAt hg (bundleEndDolbeaultD L₀ E 0 q η) i y =
      ttRight (ttLeft (ttA hg i) (ttD F)) (ttB hg i) y := by
  dsimp
  rw [ttNativeAt_D hg _ i y hi]
  let A := ttA hg i
  let B := ttB hg i
  have hA (a : Fin 4) (b : Fin 10) :
      DifferentiableAt ℂ (fun z=>A z a b) y :=
    (ttA_holo hg i y hi a b).differentiableAt (by simp)
  have hB (a : Fin 10) (b : Fin 4) :
      DifferentiableAt ℂ (fun z=>B z a b) y :=
    (ttB_holo hg i y hi a b).differentiableAt (by simp)
  have hL (a : Fin 4) (b : Fin 10) :
      DifferentiableAt ℝ (fun z=>ttLeft A F z a b) y :=
    DifferentiableAt.fun_sum (fun j _ => ((hA a j).restrictScalars ℝ).smul
      ((hs j b).differentiable (by simp) y))
  have hU := (isOpen_ppavBaseSet hg i).preimage
    (show Continuous Q from QuotientAddGroup.continuous_mk)
  have he : ttD (ttNativeAt hg (ttDescend hg F) i) y=ttD (ttRight (ttLeft A F) B) y := by
    apply Matrix.ext
    intro a b
    apply chartDbar_congr
    filter_upwards [hU.mem_nhds hi] with z hz
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt (0+q) PV)=>M a b)
      (ttDescend_local hg F hF hker i z hz)
  rw [he,ttD_right_holo B (ttLeft A F) y hB hL]
  have hd := ttD_left_holo A F y hA (fun a b => (hs a b).differentiable (by simp) y)
  ext a b v
  simp only [ttRight]
  exact congrArg (fun H : Matrix (Fin 4) (Fin 10) (Alt ((0+q)+1) PV) =>
    (∑ j : Fin 10, B y j b • H a j) v) hd

private theorem ttLift_D_restrict {q : ℕ} (η : BundleEndPureForm L₀ E 0 q)
    (i : X) (y : PV) (hi : Q y ∈ ppavBaseSet hg i) :
    ttRight (ttD (ttLift hg η.val)) (ttB hg i) y =
      ttLeft (ttB hg i) (ttNativeAt hg (bundleEndDolbeaultD L₀ E 0 q η) i) y := by
  let B := ttB hg i
  have hB (a : Fin 10) (b : Fin 4) :
      DifferentiableAt ℂ (fun z=>B z a b) y :=
    (ttB_holo hg i y hi a b).differentiableAt (by simp)
  have hF (a b : Fin 10) :
      DifferentiableAt ℝ (fun z=>ttLift hg η.val z a b) y :=
    (ttLift_smooth hg η.property a b).differentiable (by simp) y
  rw [←ttD_right_holo B _ y hB hF]
  have hU := (isOpen_ppavBaseSet hg i).preimage
    (show Continuous Q from QuotientAddGroup.continuous_mk)
  have hloc (z : PV) (hz : Q z ∈ ppavBaseSet hg i) :
      ttRight (ttLift hg η.val) B z=ttLeft B (ttNativeAt hg η.val i) z := by
    ext a b v
    have h := congrArg (fun F : Matrix (Fin 10) (Fin 10) (Alt (0+q) PV)=>
      (fun a b=>F a b v : Matrix (Fin 10) (Fin 10) ℂ))
      (ttLift_local hg η.val i z hz)
    change ttEval (ttLift hg η.val) z v=ttEval (ttLiftAt hg η.val i) z v at h
    have he : ttEval (ttRight (ttLift hg η.val) B) z v =
        ttEval (ttLeft B (ttNativeAt hg η.val i)) z v := by
      simp only [ttEval_right,ttEval_left,h,ttLiftAt]
      calc
        _ = ttB hg i z*ttEval (ttNativeAt hg η.val i) z v*
            (ttA hg i z*(ttP hg z*B z)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [show ttP hg z*B z=B z from ttPB hg i z hz,
            show ttA hg i z*B z=1 from ttAB hg i z hz,Matrix.mul_one]
    exact congrArg (fun M : Matrix (Fin 10) (Fin 4) ℂ=>M a b) he
  have he : ttD (ttRight (ttLift hg η.val) B) y=ttD (ttLeft B (ttNativeAt hg η.val i)) y := by
    apply Matrix.ext
    intro a b
    apply chartDbar_congr
    filter_upwards [hU.mem_nhds hi] with z hz
    exact congrArg (fun M : Matrix (Fin 10) (Fin 4) (Alt (0+q) PV)=>M a b) (hloc z hz)
  have hF' (a b : Fin 4) : DifferentiableAt ℝ
      (fun z=>ttNativeAt hg η.val i z a b) y :=
    ((η.property.1 i a b).contDiffAt (hU.mem_nhds hi)).differentiableAt (by simp)
  rw [he,ttD_left_holo B (ttNativeAt hg η.val i) y hB hF']
  have hc := ttNativeAt_D hg η i y hi
  apply Matrix.ext
  intro a b
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) (Alt ((0+q)+1) PV)=>
    ∑ j : Fin 4, B y a j • M j b) hc.symm

end NativeFormTransport

end
end TruthMines.Results.WeakSemiregularityObstruction
