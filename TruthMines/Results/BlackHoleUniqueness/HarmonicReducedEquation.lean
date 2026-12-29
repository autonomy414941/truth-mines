module

public import TruthMines.Results.BlackHoleUniqueness.Calculus4
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Cauchy

/-!
# Harmonic coordinate reduction of the actual vacuum Ricci equations
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Finset Matrix Set Topology
open scoped ContDiff
open TruthMines.BlackHoleUniqueness

namespace TruthMines.BlackHoleUniqueness.HarmonicReduced

abbrev I := Fin 4
abbrev TwoJet := I → I → I → I → ℝ
abbrev OneJet := I → I → I → ℝ

def DG (g : Sym2Field4) (x : Vec4) : OneJet :=
  fun a b c => pderiv4 a (fun y => g y b c) x

def DDG (g : Sym2Field4) (x : Vec4) : TwoJet :=
  fun a b c d => pderiv4 a (pderiv4 b (fun y => g y c d)) x

private def principalTrace (k : Matrix I I ℝ) (H : TwoJet) (i j : I) : ℝ :=
  ∑ a, ∑ b, k a b * (H a j i b + H a i j b - H a b j i -
    (H j a i b + H j i a b - H j b a i))

private def gaugeJet (k : Matrix I I ℝ) (H : TwoJet) (i j : I) : ℝ :=
  ∑ a, ∑ b, k a b * (H i a j b - (1/2:ℝ) * H i j a b)

private def waveJet (k : Matrix I I ℝ) (H : TwoJet) (i j : I) : ℝ :=
  ∑ a, ∑ b, k a b * H a b i j

private theorem principal_cancel (k : Matrix I I ℝ) (H : TwoJet)
    (sk : ∀ a b, k a b = k b a)
    (hd : ∀ a b c d, H a b c d = H b a c d)
    (hm : ∀ a b c d, H a b c d = H a b d c) (i j : I) :
    principalTrace k H i j = gaugeJet k H i j + gaugeJet k H j i - waveJet k H i j := by
  have sw : (∑ a, ∑ b, k a b * H j b a i) = ∑ a, ∑ b, k a b * H j a i b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sk b a, hm j a b i]
  calc
    _ = gaugeJet k H i j + gaugeJet k H j i - waveJet k H i j +
        (∑ a, ∑ b, k a b * H j b a i) - (∑ a, ∑ b, k a b * H j a i b) := by
      unfold principalTrace gaugeJet waveJet
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hd a j i b,hd a i j b,hd j i a b,hm a b j i]
      ring
    _ = _ := by rw [sw]; ring

set_option maxHeartbeats 500000 in
private theorem native_principal (g : Sym2Field4) (x : Vec4)
    (hs : ∀ᶠ z in 𝓝 x, (g z).IsSymm)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (i j : I) :
    let k := (g x)⁻¹; let H := DDG g x
    principalTrace k H i j = gaugeJet k H i j + gaugeJet k H j i - waveJet k H i j := by
  change principalTrace (g x)⁻¹ (DDG g x) i j = _
  refine principal_cancel (g x)⁻¹ (DDG g x) ?_ (fun a b c d => pderiv4_comm a b (reg c d)) ?_ i j
  · intro a b
    exact (hs.self_of_nhds.inv.apply b a)
  · intro a b c d
    have he : (fun z => g z c d) =ᶠ[𝓝 x] (fun z => g z d c) :=
      hs.mono fun z hz => hz.apply d c
    have he' : pderiv4 b (fun z => g z c d) =ᶠ[𝓝 x] pderiv4 b (fun z => g z d c) :=
      (he.fderiv (𝕜:=ℝ)).mono fun z hz => congrArg (fun v : Vec4 →L[ℝ] ℝ => v (basisVec4 b)) hz
    exact pderiv4_eq_of_eventuallyEq he' a

def christNum (d : OneJet) (i j b : I) : ℝ := d i j b + d j i b - d b i j
def gaugeNum (d : OneJet) (a b i : I) : ℝ := d a i b - (1/2:ℝ)*d i a b
def invRate (k : Matrix I I ℝ) (d : OneJet) (p a b : I) : ℝ :=
  -∑ m, ∑ n, k a m * d p m n * k n b

/-- The lowered wave-coordinate gauge function, expressed on the original chart. -/
def gauge (g : Sym2Field4) (i : I) (x : Vec4) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * gaugeNum (DG g x) a b i

private theorem regFirst (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (a b : I) :
    DifferentiableAt ℝ (fun z => g z a b) x :=
  ((reg a b).of_le one_le_two).differentiableAt one_ne_zero

private theorem regJet (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (p a b : I) :
    DifferentiableAt ℝ (fun z => DG g z p a b) x :=
  (contDiffAt_pderiv4 (n:=1) p (reg a b) (by norm_num)).differentiableAt one_ne_zero

private theorem regC (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (i j b : I) :
    DifferentiableAt ℝ (fun y => christNum (DG g y) i j b) x :=
  ((regJet g x reg i j b).add (regJet g x reg j i b)).sub (regJet g x reg b i j)

private theorem regW (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (a b i : I) :
    DifferentiableAt ℝ (fun y => gaugeNum (DG g y) a b i) x :=
  (regJet g x reg a i b).sub ((regJet g x reg i a b).const_mul _)

private theorem derivC (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (p i j b : I) :
    pderiv4 p (fun y => christNum (DG g y) i j b) x=christNum (DDG g x p) i j b := by
  unfold christNum
  rw [pderiv4_sub ((regJet g x reg i j b).fun_add (regJet g x reg j i b)) (regJet g x reg b i j),
      pderiv4_add (regJet g x reg i j b) (regJet g x reg j i b)]
  rfl

private theorem derivW (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (p a b i : I) :
    pderiv4 p (fun y => gaugeNum (DG g y) a b i) x=gaugeNum (DDG g x p) a b i := by
  unfold gaugeNum
  rw [pderiv4_sub (regJet g x reg a i b) ((regJet g x reg i a b).const_mul _),
    pderiv4_const_mul (regJet g x reg i a b)]
  rfl

private theorem deriv_christoffel (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (det : IsUnit (g x).det) (p a i j : I) :
    pderiv4 p (fun y => christoffel4 g y a i j) x =
      (1/2:ℝ)*∑ b, (invRate (g x)⁻¹ (DG g x) p a b*christNum (DG g x) i j b+
        (g x)⁻¹ a b*christNum (DDG g x p) i j b) := by
  let K := fun a b : I => differentiableAt_matrix_inv_entry4 (regFirst g x reg) det a b
  let h := fun b : I => (K a b).fun_mul (regC g x reg i j b)
  change pderiv4 p (fun y => (1/2:ℝ)*∑ b, (g y)⁻¹ a b*christNum (DG g y) i j b) x=_
  rw [pderiv4_const_mul (DifferentiableAt.fun_sum fun b _ => h b),
    pderiv4_sum Finset.univ (fun b _ => h b)]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [pderiv4_mul (K a b) (regC g x reg i j b),derivC g x reg,
    pderiv4_matrix_inv_entry4 det (regFirst g x reg)]
  rfl

private theorem deriv_gauge (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (det : IsUnit (g x).det) (p i : I) :
    pderiv4 p (gauge g i) x =
      (∑ a, ∑ b, invRate (g x)⁻¹ (DG g x) p a b * gaugeNum (DG g x) a b i) +
      gaugeJet (g x)⁻¹ (DDG g x) p i := by
  let K := fun a b : I => differentiableAt_matrix_inv_entry4 (regFirst g x reg) det a b
  let h := fun a b : I => (K a b).fun_mul (regW g x reg a b i)
  unfold gauge
  rw [pderiv4_sum Finset.univ (fun a _ => DifferentiableAt.fun_sum fun b _ => h a b)]
  unfold gaugeJet
  simp only [← Finset.sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [pderiv4_sum Finset.univ (fun b _ => h a b)]
  refine sum_congr rfl fun b _ => ?_
  rw [pderiv4_mul (K a b) (regW g x reg a b i),derivW g x reg,
    pderiv4_matrix_inv_entry4 det (regFirst g x reg)]
  rfl

def firstChrist (k : Matrix I I ℝ) (d : OneJet) (a i j : I) : ℝ :=
  (1/2:ℝ)*∑ b, k a b*christNum d i j b

def christSquare (k : Matrix I I ℝ) (d : OneJet) (i j : I) : ℝ :=
  ∑ a, ∑ m, (firstChrist k d a a m * firstChrist k d m j i -
    firstChrist k d a j m * firstChrist k d m a i)

def invTrace (k : Matrix I I ℝ) (d : OneJet) (i j : I) : ℝ :=
  ∑ a, ∑ b, (invRate k d a a b * christNum d j i b -
    invRate k d j a b * christNum d a i b)

def invGauge (k : Matrix I I ℝ) (d : OneJet) (i j : I) : ℝ :=
  ∑ a, ∑ b, invRate k d i a b * gaugeNum d a b j

/-- Explicit quadratic polynomial in first derivatives once the inverse metric
is fixed. No second derivative or unspecified lower-order residual is hidden. -/
def lowerOrder (k : Matrix I I ℝ) (d : OneJet) (i j : I) : ℝ :=
  christSquare k d i j + (invTrace k d i j-invGauge k d i j-invGauge k d j i)/2

private theorem decomposed_ricci (g : Sym2Field4) (x : Vec4)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (det : IsUnit (g x).det) (i j : I) :
    ricci4 g x i j =
      (1/2:ℝ)*principalTrace (g x)⁻¹ (DDG g x) i j +
      (1/2:ℝ)*invTrace (g x)⁻¹ (DG g x) i j + christSquare (g x)⁻¹ (DG g x) i j := by
  let k := (g x)⁻¹
  let d := DG g x
  let H := DDG g x
  have term (a : I) :
      pderiv4 a (fun y => christoffel4 g y a j i) x-pderiv4 j (fun y => christoffel4 g y a a i) x =
        (1/2:ℝ)*(∑ b, k a b*(christNum (H a) j i b-christNum (H j) a i b)) +
         (1/2:ℝ)*∑ b, (invRate k d a a b*christNum d j i b-invRate k d j a b*christNum d a i b) := by
    rw [deriv_christoffel g x reg det,deriv_christoffel g x reg det]
    dsimp only [k,d,H]
    simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  unfold ricci4 riemann4
  simp_rw [term]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

/-- Ricci as diagonal hyperbolic principal part, derivative of the contracted
wave-coordinate gauge, and a true first-jet quadratic polynomial. -/
theorem ricci_wave_formula (g : Sym2Field4) (x : Vec4)
    (hs : ∀ᶠ z in 𝓝 x, (g z).IsSymm)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (det : IsUnit (g x).det) (i j : I) :
    2*ricci4 g x i j =
      -(∑ a, ∑ b, (g x)⁻¹ a b * pderiv4 a (pderiv4 b (fun z => g z i j)) x) +
        pderiv4 i (gauge g j) x + pderiv4 j (gauge g i) x +
          2*lowerOrder (g x)⁻¹ (DG g x) i j := by
  rw [decomposed_ricci g x reg det,native_principal g x hs reg,deriv_gauge g x reg det,
    deriv_gauge g x reg det]
  unfold lowerOrder invGauge waveJet DDG
  ring

/-- In harmonic coordinates, the unaltered Ricci vacuum component is precisely
a quasilinear wave equation for the corresponding actual metric component. -/
theorem vacuum_iff_wave (g : Sym2Field4) (x : Vec4)
    (hs : ∀ᶠ z in 𝓝 x, (g z).IsSymm)
    (reg : ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) x) (det : IsUnit (g x).det)
    (hg : ∀ a, gauge g a =ᶠ[𝓝 x] fun _ => 0) (i j : I) :
    ricci4 g x i j=0 ↔
      (∑ a, ∑ b, (g x)⁻¹ a b * pderiv4 a (pderiv4 b (fun z => g z i j)) x) =
        2*lowerOrder (g x)⁻¹ (DG g x) i j := by
  have e := ricci_wave_formula g x hs reg det i j
  rw [pderiv4_eq_of_eventuallyEq (hg j) i,pderiv4_eq_of_eventuallyEq (hg i) j,
    pderiv4_const,pderiv4_const] at e
  constructor <;> intro h <;> linarith

/-- The upper gauge source is the usual contraction of the existing Christoffel symbols. -/
def contractedGamma (g : Sym2Field4) (x : Vec4) (m : I) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * christoffel4 g x m a b

private theorem contracted_num (k : Matrix I I ℝ) (d : OneJet)
    (sk : ∀ a b, k a b=k b a) (sd : ∀ a b c, d a b c=d a c b) (m : I) :
    (∑ a, ∑ b, k a b * christNum d a b m) =
      2*∑ a, ∑ b, k a b * gaugeNum d a b m := by
  have swap : (∑ a, ∑ b, k a b*d b a m) = ∑ a, ∑ b, k a b*d a m b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [sk b a,sd a b m]
  calc
    _ = 2*(∑ a, ∑ b, k a b*gaugeNum d a b m) + (∑ a, ∑ b, k a b*d b a m) -
        (∑ a, ∑ b, k a b*d a m b) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      unfold christNum gaugeNum
      rw [sd a b m]
      ring
    _ = _ := by rw [swap]; ring

private theorem sum_rotate (f : I→I→I→ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem contractedGamma_eq_raise (g : Sym2Field4) (x : Vec4)
    (hs : ∀ᶠ z in 𝓝 x, (g z).IsSymm) (m : I) :
    contractedGamma g x m = ∑ c, (g x)⁻¹ m c * gauge g c x := by
  let k := (g x)⁻¹
  let d := DG g x
  have sk : ∀ a b : I,k a b=k b a := fun a b => hs.self_of_nhds.inv.apply b a
  have sd : ∀ a b c : I,d a b c=d a c b := fun a b c =>
    pderiv4_eq_of_eventuallyEq (hs.mono fun z hz => hz.apply c b) a
  change (∑ a, ∑ b, k a b * firstChrist k d m a b)=_
  calc
    _ = ∑ a, ∑ b, ∑ c, (k m c/2)*(k a b*christNum d a b c) := by
      unfold firstChrist
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [←mul_assoc,Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ c, ∑ a, ∑ b, (k m c/2)*(k a b*christNum d a b c) := sum_rotate _
    _ = _ := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [←Finset.mul_sum,contracted_num k d sk sd c]
      change (k m c/2)*(2*∑ a, ∑ b,k a b*gaugeNum d a b c) = k m c * ∑ a, ∑ b,k a b*gaugeNum d a b c
      ring

theorem contractedGamma_zero_iff (g : Sym2Field4) (x : Vec4)
    (hs : ∀ᶠ z in 𝓝 x, (g z).IsSymm) (det : IsUnit (g x).det) :
    (∀ a, contractedGamma g x a=0) ↔ (∀ a, gauge g a x=0) := by
  constructor
  · intro h
    have eq : ((g x)⁻¹).mulVec (fun a => gauge g a x) = 0 :=
      funext fun a => (contractedGamma_eq_raise g x hs a).symm.trans (h a)
    have h2 := congrArg (g x).mulVec eq
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ det,Matrix.one_mulVec,Matrix.mulVec_zero] at h2
    exact fun a => congrFun h2 a
  · intro h a
    rw [contractedGamma_eq_raise g x hs]
    simp [h]

/-- The genuinely usual wave-coordinate hypothesis is enough on an arbitrary
open chart: vanishing upstairs is identified before differentiating downstairs. -/
theorem vacuum_chart_wave_iff (g : Sym2Field4) {U : Set Vec4} (hU : IsOpen U)
    (hs : ∀ x∈U,(g x).IsSymm) (det : ∀ x∈U,IsUnit (g x).det)
    (reg : ∀ a b, ContDiffOn ℝ 2 (fun z => g z a b) U)
    (hg : ∀ x∈U,∀ a,contractedGamma g x a=0) {x : Vec4} (hx : x∈U) (i j : I) :
    ricci4 g x i j=0 ↔
      (∑ a, ∑ b, (g x)⁻¹ a b * pderiv4 a (pderiv4 b (fun z => g z i j)) x) =
        2*lowerOrder (g x)⁻¹ (DG g x) i j := by
  have sym {z : Vec4} (hz : z ∈ U) : ∀ᶠ y in 𝓝 z, (g y).IsSymm := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hs y hy
  apply vacuum_iff_wave g x (sym hx) (fun a b => (reg a b).contDiffAt (hU.mem_nhds hx)) (det x hx)
  intro a
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (contractedGamma_zero_iff g y (sym hy) (det y hy)).1 (hg y hy) a

/-- The entire reduced source is jointly smooth in inverse metric values and
first jets. This is a finite-dimensional map, not a claimed Sobolev Moser estimate. -/
theorem lowerOrder_smooth (i j : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : (I → I → ℝ) × OneJet => lowerOrder (Matrix.of v.1) v.2 i j) := by
  unfold lowerOrder christSquare invTrace invGauge firstChrist christNum invRate gaugeNum
  simp only [Matrix.of_apply]
  fun_prop (disch := norm_num)


/-- A component of the genuine vacuum equation in harmonic coordinates is precisely
an instance of the principal operator used in the smooth Cauchy interface. -/
theorem vacuum_iff_principalValue (g : Sym2Field4) {U : Set Vec4} (hU : IsOpen U)
    (hs : ∀ x∈U,(g x).IsSymm) (det : ∀ x∈U,IsUnit (g x).det)
    (reg : ∀ a b, ContDiffOn ℝ 2 (fun z => g z a b) U)
    (hg : ∀ x∈U,∀ a,contractedGamma g x a=0) {x : Vec4} (hx : x∈U) (i j : I) :
    ricci4 g x i j=0 ↔
      TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.principalValue (g x)⁻¹ (fun z=>g z i j) x =
        2*lowerOrder (g x)⁻¹ (DG g x) i j :=
  vacuum_chart_wave_iff g hU hs det reg hg hx i j

end TruthMines.BlackHoleUniqueness.HarmonicReduced
