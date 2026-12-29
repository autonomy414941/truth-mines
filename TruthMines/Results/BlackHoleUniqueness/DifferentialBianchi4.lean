module

public import TruthMines.Results.BlackHoleUniqueness.Calculus4
public import TruthMines.Core.Geometry.Lorentzian.ConnectionFormBianchi
public import Mathlib.Analysis.Matrix.Normed

/-!
# Differential and once-contracted Bianchi identities, in native `Vec4` components

The indices of `riemann4` are (output, acted-on, first curvature direction,
second curvature direction). Our trace is exactly the original `ricci4`;
no flatness or differential Bianchi identity is an assumption.
See Schlue, *Decay of the Weyl curvature in expanding black hole cosmologies*,
§2.3, equations (2.20)–(2.24).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open scoped Matrix.Norms.Operator BigOperators
namespace TruthMines.BlackHoleUniqueness.DifferentialBianchi4
open TruthMines.BlackHoleUniqueness TruthMines.Core.Geometry.Lorentzian.ConnectionForm Set
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
def connectionMatrix (h : Sym2Field4) (i : Fin 4) (x : Vec4) : Mat4 := fun a b => christoffel4 h x a i b
def curvatureMatrix (h : Sym2Field4) (i j : Fin 4) (x : Vec4) : Mat4 := fun a b => riemann4 h x a b i j

/-- A finite real matrix field is as smooth as its coordinate entries. The
result uses the normed matrix type rather than assuming a product norm. -/
theorem smooth_matrix {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d:ℕ} {r:ℕ∞ω} {F:E→Matrix (Fin d) (Fin d) ℝ} {x:E}
    (s:∀a b,ContDiffAt ℝ r (fun y=>F y a b) x) : ContDiffAt ℝ r F x := by
  let L : (Fin d→Fin d→ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.ofLinearEquiv ℝ : (Fin d→Fin d→ℝ) ≃ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ).toLinearMap.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun i=>contDiffAt_pi.mpr (s i))

private theorem entry_dir (F : Vec4 → Mat4) {x : Vec4} (hF : DifferentiableAt ℝ F x) (i a b : Fin 4):
    (dir (basisVec4 i) F x) a b = pderiv4 i (fun z => F z a b) x := by
  let ev : Mat4 →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  have dc := (ev.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  change ev (fderiv ℝ F x (basisVec4 i)) = (fderiv ℝ (ev ∘ F) x) (basisVec4 i)
  rw [dc]
  rfl

private theorem gamma_smooth {h : Sym2Field4} {U : Set Vec4} (ho : IsOpen U)
    (hm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) U)
    (hd : ∀ z ∈ U, (h z).det ≠ 0) {x : Vec4} (hx : x ∈ U) (i : Fin 4) :
    ContDiffAt ℝ 2 (connectionMatrix h i) x :=
  smooth_matrix (fun a b => ((contDiffOn_christoffel4 ho hm hd a i b).contDiffAt (ho.mem_nhds hx)).of_le (by simp))

theorem strength_eq_native {h : Sym2Field4} {U : Set Vec4} (ho : IsOpen U)
    (hm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) U)
    (hd : ∀ z ∈ U, (h z).det ≠ 0) {x : Vec4} (hx : x ∈ U) (i j : Fin 4) :
    curvature basisVec4 (connectionMatrix h) i j x = curvatureMatrix h i j x := by
  have ds (k : Fin 4) := (gamma_smooth ho hm hd hx k).differentiableAt (by norm_num)
  ext a b
  change ((dir (basisVec4 i) (connectionMatrix h j) x - dir (basisVec4 j) (connectionMatrix h i) x +
    connectionMatrix h i x * connectionMatrix h j x - connectionMatrix h j x * connectionMatrix h i x) a b) = riemann4 h x a b i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,entry_dir _ (ds j),entry_dir _ (ds i)]
  unfold connectionMatrix riemann4
  rw [Finset.sum_sub_distrib]
  abel
/-- One exterior covariant derivative term in the commuting four-dimensional
coordinates, in the endomorphism slots of the original Riemann tensor. -/
def exteriorComponent (h : Sym2Field4) (x : Vec4) (a b i j k : Fin 4) : ℝ :=
  pderiv4 i (fun z => riemann4 h z a b j k) x +
    ∑ s : Fin 4, (christoffel4 h x a i s * riemann4 h x s b j k -
      riemann4 h x a s j k * christoffel4 h x s i b)

theorem coordinateExteriorBianchi {h : Sym2Field4} {U : Set Vec4} (ho : IsOpen U)
    (hm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) U)
    (hd : ∀ z ∈ U, (h z).det ≠ 0) {x : Vec4} (hx : x ∈ U) (a b i j k : Fin 4) :
    exteriorComponent h x a b i j k + exteriorComponent h x a b j k i +
      exteriorComponent h x a b k i j = 0 := by
  let G := connectionMatrix h
  have sm (i j : Fin 4) : ContDiffAt ℝ 2 (curvatureMatrix h i j) x :=
    smooth_matrix (fun u v => ((contDiffOn_riemann4 ho hm hd u v i j).contDiffAt (ho.mem_nhds hx)).of_le (by simp))
  have germ (j k : Fin 4) : curvature basisVec4 G j k =ᶠ[nhds x] curvatureMatrix h j k := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact strength_eq_native ho hm hd hz j k
  have equal (i j k : Fin 4) : (exteriorTerm basisVec4 G i j k x) a b = exteriorComponent h x a b i j k := by
    unfold exteriorTerm
    have de : dir (basisVec4 i) (curvature basisVec4 G j k) x =
        dir (basisVec4 i) (curvatureMatrix h j k) x := congrArg (fun f : Vec4 →L[ℝ] Mat4 => f (basisVec4 i)) (germ j k).fderiv_eq
    rw [de,(germ j k).eq_of_nhds]
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,entry_dir _ ((sm j k).differentiableAt (by norm_num))]
    unfold exteriorComponent curvatureMatrix G connectionMatrix
    rw [Finset.sum_sub_distrib]
    abel
  have eq := congrArg (fun A : Mat4 => A a b) (exterior_bianchi basisVec4 G (gamma_smooth ho hm hd hx) i j k)
  simpa only [Matrix.add_apply,Matrix.zero_apply,equal] using eq

/-- Actual Levi–Civita covariant derivative of the original four-dimensional
`(1,3)` coordinate Riemann tensor, including the two alternating slots. -/
def curvatureDerivative (h : Sym2Field4) (x : Vec4) (a b i j k : Fin 4) : ℝ :=
  exteriorComponent h x a b i j k -
    ∑ s : Fin 4, (christoffel4 h x s i j * riemann4 h x a b s k +
      christoffel4 h x s i k * riemann4 h x a b j s)

/-- The covariant second Bianchi identity uses all four tensor connection terms,
not just the exterior derivative of the matrix of two-forms. -/
theorem fullBianchi {h : Sym2Field4} {U : Set Vec4} (ho : IsOpen U)
    (hm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) U)
    (hsy : ∀ z ∈ U, (h z).IsSymm) (hd : ∀ z ∈ U, (h z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (a b i j k : Fin 4) :
    curvatureDerivative h x a b i j k + curvatureDerivative h x a b j k i +
      curvatureDerivative h x a b k i j = 0 := by
  let G (s i j : Fin 4) := christoffel4 h x s i j
  let R (i j : Fin 4) := riemann4 h x a b i j
  let t (i j k s : Fin 4) := G s i j * R s k + G s i k * R j s
  have eq (s : Fin 4) : t i j k s + t j k i s + t k i j s = 0 := by
    unfold t G R
    rw [christoffel4_symm_on ho hsy hx s j i,christoffel4_symm_on ho hsy hx s k i,
      christoffel4_symm_on ho hsy hx s k j,riemann4_skew_directions h x a b j s,riemann4_skew_directions h x a b k s,
      riemann4_skew_directions h x a b i s]
    ring
  have trace : (∑ s, t i j k s) + (∑ s, t j k i s) + (∑ s, t k i j s) = 0 := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => eq s
  change (exteriorComponent h x a b i j k - (∑ s, t i j k s)) +
    (exteriorComponent h x a b j k i - (∑ s, t j k i s)) +
    (exteriorComponent h x a b k i j - (∑ s, t k i j s)) = 0
  linarith only [coordinateExteriorBianchi ho hm hd hx a b i j k,trace]

/-- Covariant derivative of the existing native Ricci tensor in direction `i`. -/
def ricciDerivative (h : Sym2Field4) (x : Vec4) (b i k : Fin 4) : ℝ :=
  pderiv4 i (fun z => ricci4 h z b k) x -
    ∑ s : Fin 4, (christoffel4 h x s i b * ricci4 h x s k +
      christoffel4 h x s i k * ricci4 h x b s)

theorem curvatureDerivative_trace {h : Sym2Field4} {U : Set Vec4} (ho : IsOpen U)
    (hm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) U)
    (hd : ∀ z ∈ U, (h z).det ≠ 0) {x : Vec4} (hx : x ∈ U) (b i k : Fin 4) :
    (∑ s : Fin 4, curvatureDerivative h x s b i s k) = ricciDerivative h x b i k := by
  have grad : pderiv4 i (fun z => ricci4 h z b k) x =
      ∑ s : Fin 4, pderiv4 i (fun z => riemann4 h z s b s k) x := by
    unfold ricci4
    exact pderiv4_sum Finset.univ (fun s _ => ((contDiffOn_riemann4 ho hm hd s b s k).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by simp)) i
  let G (a b : Fin 4) := christoffel4 h x a i b
  let R (a b c d : Fin 4) := riemann4 h x a b c d
  have cancel : (∑ s : Fin 4, ∑ q : Fin 4, G s q * R q b s k) =
      ∑ s : Fin 4, ∑ q : Fin 4, G q s * R s b q k := Finset.sum_comm
  have src : (∑ s : Fin 4, ∑ q : Fin 4, R s q s k * G q b) =
      ∑ q : Fin 4, G q b * (∑ s : Fin 4, R s q s k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  have last : (∑ s : Fin 4, ∑ q : Fin 4, G q k * R s b s q) =
      ∑ q : Fin 4, G q k * (∑ s : Fin 4, R s b s q) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.mul_sum]
  unfold curvatureDerivative exteriorComponent ricciDerivative
  rw [grad]
  simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  change ((∑ s, pderiv4 i (fun z => riemann4 h z s b s k) x) +
    ((∑ s : Fin 4, ∑ q : Fin 4, G s q * R q b s k) - (∑ s : Fin 4, ∑ q : Fin 4, R s q s k * G q b))) -
    ((∑ s : Fin 4, ∑ q : Fin 4, G q s * R s b q k) + (∑ s : Fin 4, ∑ q : Fin 4, G q k * R s b s q)) =
    (∑ s, pderiv4 i (fun z => riemann4 h z s b s k) x) -
    ((∑ q : Fin 4, G q b * (∑ s : Fin 4, R s q s k)) + (∑ q : Fin 4, G q k * (∑ s : Fin 4, R s b s q)))
  rw [cancel,src,last]
  ring
private theorem derivative_skew (h : Sym2Field4) (x : Vec4) (a b i j k : Fin 4) :
    curvatureDerivative h x a b i j k = -curvatureDerivative h x a b i k j := by
  let R (a b j k : Fin 4) := riemann4 h x a b j k
  let G (a j : Fin 4) := christoffel4 h x a i j
  have sw (a b j k : Fin 4) : R a b j k = -R a b k j := riemann4_skew_directions h x a b j k
  have ex : (∑ s : Fin 4, (G a s * R s b j k - R a s j k * G s b)) =
      -(∑ s : Fin 4, (G a s * R s b k j - R a s k j * G s b)) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [sw s b j k,sw a s j k]
    ring
  have lo : (∑ s : Fin 4, (G s j * R a b s k + G s k * R a b j s)) =
      -(∑ s : Fin 4, (G s k * R a b s j + G s j * R a b k s)) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [sw a b j s,sw a b k s]
    ring
  have fc : (fun z => riemann4 h z a b j k) = fun z => -riemann4 h z a b k j :=
    funext fun z => riemann4_skew_directions h z a b j k
  unfold curvatureDerivative exteriorComponent
  rw [fc,pderiv4_neg]
  change -pderiv4 i (fun z => riemann4 h z a b k j) x + (∑ s, (G a s * R s b j k - R a s j k * G s b)) -
    (∑ s, (G s j * R a b s k + G s k * R a b j s)) =
    -(pderiv4 i (fun z => riemann4 h z a b k j) x + (∑ s, (G a s * R s b k j - R a s k j * G s b)) -
    (∑ s, (G s k * R a b s j + G s j * R a b k s)))
  rw [ex,lo]
  ring

/-- The once-contracted Bianchi identity retains both covariant Ricci derivative
terms in their original order. It holds before assuming vacuum. -/
theorem contractedBianchi {h : Sym2Field4} {U : Set Vec4} (ho : IsOpen U)
    (hm : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z a b) U)
    (hsy : ∀ z ∈ U, (h z).IsSymm) (hd : ∀ z ∈ U, (h z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (b j k : Fin 4) :
    (∑ s : Fin 4, curvatureDerivative h x s b s j k) = ricciDerivative h x b j k - ricciDerivative h x b k j := by
  have cyc : ∑ s : Fin 4, (curvatureDerivative h x s b s j k + curvatureDerivative h x s b j k s +
      curvatureDerivative h x s b k s j) = 0 :=
    Finset.sum_eq_zero fun s _ => fullBianchi ho hm hsy hd hx s b s j k
  simp_rw [Finset.sum_add_distrib] at cyc
  have sw : (∑ s : Fin 4, curvatureDerivative h x s b j k s) =
      -(∑ s : Fin 4, curvatureDerivative h x s b j s k) := by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => derivative_skew h x s b j k s
  rw [sw,curvatureDerivative_trace ho hm hd hx,curvatureDerivative_trace ho hm hd hx] at cyc
  linarith only [cyc]

/-- The actual native vacuum equations imply the source-free curvature-divergence
equation without any separate Bianchi, divergence, or Ricci-derivative assumption. -/
theorem vacuumDivergence {h : Sym2Field4} {U : Set Vec4} (hv : SatisfiesEinsteinVacuum4 h U)
    {x : Vec4} (hx : x ∈ U) (b j k : Fin 4) : (∑ s : Fin 4, curvatureDerivative h x s b s j k) = 0 := by
  have dr (b i k : Fin 4) : ricciDerivative h x b i k = 0 := by
    have eq : (fun z => ricci4 h z b k) =ᶠ[nhds x] (fun _ => 0) :=
      Filter.mem_of_superset (hv.isOpen_domain.mem_nhds hx) (fun z hz => hv.ricci_zero z hz b k)
    unfold ricciDerivative
    rw [pderiv4_eq_of_eventuallyEq eq i,pderiv4_const]
    simp [hv.ricci_zero x hx]
  rw [contractedBianchi hv.isOpen_domain hv.smooth (fun z hz => (hv.lorentzian z hz).isSymm)
    (fun z hz => ne_of_lt (hv.lorentzian z hz).det_neg) hx,dr,dr,sub_zero]
end TruthMines.BlackHoleUniqueness.DifferentialBianchi4
