module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonPolarization
public import TruthMines.Core.Geometry.Lorentzian.ScalarFirstJet
/-! # First derivative and exact finite trace cancellation of polarized superenergy -/
@[expose] public noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwell
variable {ι E H M : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
variable {p : M} {t : TangentSpace I p}
private def hasa (p : M) (t : TangentSpace I p) (f : M → ℝ) (s : ℝ) : Prop :=
  MDifferentiableAt I 𝓘(ℝ,ℝ) f p ∧ mvfderiv I f p t = s
private theorem atom {f : M → ℝ} (h : MDifferentiableAt I 𝓘(ℝ,ℝ) f p) : hasa p t f (mvfderiv I f p t) := ⟨h,rfl⟩
private theorem addRate {f g : M → ℝ} {x y : ℝ} (a : hasa p t f x) (b : hasa p t g y) :
    hasa p t (fun q => f q + g q) (x+y) := by
  refine ⟨a.1.add b.1,?_⟩
  change mvfderiv I (f+g) p t = _
  rw [mvfderiv_add a.1 b.1]; exact congrArg₂ (· + ·) a.2 b.2
private theorem subRate {f g : M → ℝ} {x y : ℝ} (a : hasa p t f x) (b : hasa p t g y) :
    hasa p t (fun q => f q - g q) (x-y) := by
  refine ⟨a.1.sub b.1,?_⟩
  change mvfderiv I (f-g) p t = _
  rw [mvfderiv_sub a.1 b.1]; exact congrArg₂ (· - ·) a.2 b.2
private theorem mulRate {f g : M → ℝ} {x y : ℝ} (a : hasa p t f x) (b : hasa p t g y) :
    hasa p t (fun q => f q * g q) (x*g p+f p*y) := by
  refine ⟨a.1.mul b.1,?_⟩
  change mvfderiv I (f*g) p t = _
  rw [mvfderiv_mul a.1 b.1]
  simp only [add_apply,smul_apply,smul_eq_mul,a.2,b.2]
  ring
private theorem scaleRate (r : ℝ) {f : M → ℝ} {x : ℝ} (a : hasa p t f x) :
    hasa p t (fun q => r * f q) (r*x) := by
  have c : hasa p t (fun _ : M => r) 0 := ⟨mdifferentiableAt_const,by rw [mvfderiv_const]; rfl⟩
  simpa only [zero_mul,zero_add] using mulRate c a
omit [DecidableEq ι] in
private theorem sumRate {F : ι → M → ℝ} {s : ι → ℝ} (h : ∀ i, hasa p t (F i) (s i)) :
    hasa p t (fun q => ∑ i, F i q) (∑ i, s i) := by
  have reg : MDifferentiableAt I 𝓘(ℝ,ℝ) (∑ i, F i) p := .sum fun i _ => (h i).1
  have du := ScalarFirstJet.rate_sum F (fun i => (h i).1) t
  change mvfderiv I (∑ i, F i) p t = _ at du
  have out : hasa p t (∑ i, F i) (∑ i, s i) :=
    ⟨reg,du.trans (Finset.sum_congr rfl fun i _ => (h i).2)⟩
  simpa only [← Finset.sum_apply] using out

/-- Differentiate the genuine scalar Maxwell stress of two families of actual
components, not an independent jet table. -/
theorem stressValue_rate (e : ι → ℝ) (F G : ι → ι → M → ℝ)
    (hF : ∀ i j, MDifferentiableAt I 𝓘(ℝ,ℝ) (F i j) p)
    (hG : ∀ i j, MDifferentiableAt I 𝓘(ℝ,ℝ) (G i j) p)
    (v : ι → TangentSpace I p) (t a b : ι) :
    let s := fun q => stressValue e (fun i j => F i j q) (fun i j => G i j q) a b
    MDifferentiableAt I 𝓘(ℝ,ℝ) s p ∧ mvfderiv I s p (v t) =
      stressRate e (fun i j => F i j p) (fun i j => G i j p)
        (fun s i j => mvfderiv I (F i j) p (v s)) (fun s i j => mvfderiv I (G i j) p (v s)) t a b := by
  let H (i j : ι) := mvfderiv I (F i j) p (v t)
  let K (i j : ι) := mvfderiv I (G i j) p (v t)
  have A := sumRate fun i => scaleRate (e i) (mulRate (atom (t := v t) (hF a i)) (atom (hG b i)))
  have B := sumRate fun i => scaleRate (e i) (mulRate (atom (t := v t) (hG a i)) (atom (hF b i)))
  have C := sumRate fun j => sumRate fun i => scaleRate (e j*e i) (mulRate (atom (t := v t) (hF i j)) (atom (hG i j)))
  have all := subRate (addRate A B) (scaleRate (gramEntry e a b/2) C)
  refine ⟨all.1,all.2.trans ?_⟩
  change ((∑ i, e i*(H a i*G b i p + F a i p*K b i)) + (∑ i, e i*(K a i*F b i p + G a i p*H b i))) -
    gramEntry e a b / 2 * (∑ j, ∑ i, e j*e i*(H i j*G i j p+F i j p*K i j)) =
    (∑ i, e i*(H a i*G b i p+F a i p*K b i+K a i*F b i p+G a i p*H b i)) -
    gramEntry e a b / 2 * (∑ i, ∑ j, e i*e j*(H i j*G i j p+F i j p*K i j))
  congr 1
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
omit [DecidableEq ι] in
/-- Linear combinations of source-free indexed stresses are still source-free.
The two finite sums may be exchanged; no diagonalization is assumed here. -/
private theorem contract_family {κ : Type*} [Fintype κ] (e : ι → ℝ) (f : κ → ℝ)
    (A : ι → κ → ℝ) (h : ∀ k, ∑ i, e i * A i k = 0) :
    ∑ i, e i * (∑ k, f k * A i k) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  calc
    (∑ i, e i * (f k * A i k)) = f k * (∑ i, e i*A i k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [h,mul_zero]

/-- Differentiate and contract all five terms in the signed expression of an
actual family of scalar curvature components, leaving its closed/co-closed
first-pair hypotheses explicit for the geometric theorem to discharge. -/
theorem weighted_source_free (e : ι → ℝ) (esq : ∀ i, e i*e i=1)
    (T : ι → ι → ι → ι → M → ℝ) (hT : ∀ i j k l, MDifferentiableAt I 𝓘(ℝ,ℝ) (T i j k l) p)
    (v : ι → TangentSpace I p)
    (alt : ∀ i j k l, T i j k l p = -T j i k l p)
    (dalt : ∀ t i j k l, mvfderiv I (T i j k l) p (v t) = -mvfderiv I (T j i k l) p (v t))
    (cyc : ∀ t i j k l, mvfderiv I (T i j k l) p (v t) + mvfderiv I (T j t k l) p (v i) +
      mvfderiv I (T t i k l) p (v j) = 0)
    (src : ∀ i k l, ∑ t, e t * mvfderiv I (T t i k l) p (v t) = 0) (b c d : ι) :
    ∑ a, e a * mvfderiv I (fun q => weightedSuper e (fun i j k l => T i j k l q) a b c d) p (v a) = 0 := by
  let U (k l i j : ι) := T i j k l
  let F (k l i j : ι) := U k l i j p
  let H (k l t i j : ι) := mvfderiv I (U k l i j) p (v t)
  let Z (k l k' l' t a b : ι) := stressRate e (F k l) (F k' l') (H k l) (H k' l') t a b
  have sol (k l k' l' : ι) : ∑ a, e a * Z k l k' l' a a b = 0 := by
    change (∑ a, e a*stressRate e (F k l) (F k' l') (H k l) (H k' l') a a b) = 0
    rw [contract_stressRate e esq,sourceLaw e (F k l) (F k' l') (H k l) (H k' l')
      (fun i j => alt i j k l) (fun i j => alt i j k' l')
      (fun t i j => dalt t i j k l) (fun t i j => dalt t i j k' l')
      (fun t i j => cyc t i j k l) (fun t i j => cyc t i j k' l')]
    have s (r k l : ι) : source e (H k l) r = 0 := src r k l
    simp only [s,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  have zrate (k l k' l' t a b : ι) : hasa p (v t)
      (fun q => stressValue e (fun i j => U k l i j q) (fun i j => U k' l' i j q) a b) (Z k l k' l' t a b) :=
    stressValue_rate e (U k l) (U k' l') (fun i j => hT i j k l) (fun i j => hT i j k' l') v t a b
  let A (t : ι) := ∑ k, e k * Z c k d k t t b
  let B (t : ι) := ∑ l, e l * (∑ k, e k * Z k l k l t t b)
  have dz (a : ι) : mvfderiv I (fun q => weightedSuper e (fun i j k l => T i j k l q) a b c d) p (v a) =
      A a - gramEntry e c d/4 * B a := by
    have h := subRate (sumRate fun k => scaleRate (e k) (zrate c k d k a a b))
      (scaleRate (gramEntry e c d/4) (sumRate fun l => scaleRate (e l)
        (sumRate fun k => scaleRate (e k) (zrate k l k l a a b))))
    exact h.2
  have za : ∑ a, e a*A a = 0 := contract_family e e (fun a k => Z c k d k a a b) (fun k => sol c k d k)
  have zb : ∑ a, e a*B a = 0 := contract_family e e (fun a l => ∑ k, e k*Z k l k l a a b)
    (fun l => contract_family e e (fun a k => Z k l k l a a b) (fun k => sol k l k l))
  simp_rw [dz,mul_sub,Finset.sum_sub_distrib]
  rw [za]
  have weighted : (∑ a, e a*(gramEntry e c d/4 * B a)) = (gramEntry e c d/4)*(∑ a,e a*B a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  rw [weighted,zb,mul_zero,sub_zero]
end TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwell
