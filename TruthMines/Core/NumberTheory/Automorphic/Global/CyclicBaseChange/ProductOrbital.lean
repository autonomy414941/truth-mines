/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.GroupLayer
public import Mathlib.Analysis.LConvolution
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Measure

/-! # Cyclic product orbital integrals

Arthur--Clozel I §5, (5.1)--(5.2). For genuine product groups with cyclic
shift and a return automorphism, the first coordinate identifies centralizers.
Actual Haar transport and normalized Weil quotients identify the orbital
integral of a tensor of tests with the one-component orbital integral of
their ordered convolution.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open _root_.MeasureTheory _root_.MeasureTheory.Measure Function Set
open scoped ENNReal Classical
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbital

variable {G : Type*} [Group G]

def chainNorm : ∀ m : ℕ, (Fin (m+1) → G) → G
  | 0, δ => δ 0
  | m+1, δ => δ 0 * chainNorm m (Fin.tail δ)

theorem chainNorm_eq_listProd (m : ℕ) (x : Fin (m+1) → G) :
    chainNorm m x = (List.ofFn x).prod := by
  induction m with
  | zero => simp [chainNorm,List.ofFn_succ]
  | succ m ih =>
    rw [chainNorm,ih]
    conv_rhs => rw [List.ofFn_succ]
    rfl

section PathIntegration
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

def chainConvolution (μ : Measure G) : ∀ m : ℕ, (Fin (m+1) → G → ℝ≥0∞) → G → ℝ≥0∞
  | 0, f => f 0
  | m+1, f => mlconvolution (f 0) (chainConvolution μ m (Fin.tail f)) μ

theorem measurable_chainConvolution (μ : Measure G) [SigmaFinite μ]
    (m : ℕ) (f : Fin (m+1) → G → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable (chainConvolution μ m f) := by
  induction m with
  | zero => exact hf 0
  | succ m ih =>
    exact measurable_mlconvolution μ (hf 0) (ih (Fin.tail f) (fun i => hf i.succ))

/-- Tensor test along an open path of actual twisted orbital matrix points.
The initial and terminal coordinates are kept independent. -/
def pathTest {W : Type*} [Monoid W] : ∀ m : ℕ, (Fin (m+1) → G) → (Fin (m+1) → G → W) →
    G → G → (Fin m → G) → W
  | 0, δ, f, t, z, _ => f 0 (t⁻¹ * δ 0 * z)
  | m+1, δ, f, t, z, x =>
    f 0 (t⁻¹ * δ 0 * x 0) * pathTest m (Fin.tail δ) (Fin.tail f) (x 0) z (Fin.tail x)

theorem measurable_pathTest {W : Type*} [Monoid W] [MeasurableSpace W] [MeasurableMul₂ W] (m : ℕ) (δ : Fin (m+1) → G)
    (f : Fin (m+1) → G → W) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun p : G × G × (Fin m → G) => pathTest m δ f p.1 p.2.1 p.2.2) := by
  induction m with
  | zero =>
    exact (hf 0).comp ((measurable_fst.inv.mul measurable_const).mul (measurable_fst.comp measurable_snd))
  | succ m ih =>
    let A : G × G × (Fin (m+1) → G) → G := fun p => p.2.2 0
    have hA : Measurable A := (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
    have htail : Measurable (fun p : G × G × (Fin (m+1) → G) => Fin.tail p.2.2) :=
      measurable_pi_iff.mpr fun i => (measurable_pi_apply i.succ).comp (measurable_snd.comp measurable_snd)
    have hB : Measurable (fun p : G × G × (Fin (m+1) → G) => (A p,p.2.1,Fin.tail p.2.2)) :=
      hA.prodMk ((measurable_fst.comp measurable_snd).prodMk htail)
    exact ((hf 0).comp ((measurable_fst.inv.mul measurable_const).mul hA)).mul
      ((ih (Fin.tail δ) (Fin.tail f) (fun i => hf i.succ)).comp hB)

/-- Fubini reduction of every intermediate actual group variable to
one genuine convolution of all factors, for arbitrary path length. -/
theorem lintegral_pathTest (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]
    (m : ℕ) (δ : Fin (m+1) → G)
    (f : Fin (m+1) → G → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (t z : G) :
    (∫⁻ x, pathTest m δ f t z x ∂Measure.pi (fun _ : Fin m => μ)) =
      chainConvolution μ m f (t⁻¹ * chainNorm m δ * z) := by
  induction m generalizing t with
  | zero =>
    simp [pathTest,chainConvolution,chainNorm]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => G) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0
    have hm : Measurable (pathTest (m+1) δ f t z) :=
      (measurable_pathTest (m+1) δ f hf).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [(he.symm e).lintegral_map_equiv (pathTest (m+1) δ f t z) e.symm]
    have hprod : Measurable (fun p : G × (Fin m → G) =>
        f 0 (t⁻¹*δ 0*p.1) * pathTest m (Fin.tail δ) (Fin.tail f) p.1 z p.2) := by
      exact ((hf 0).comp (measurable_const.mul measurable_fst)).mul
        ((measurable_pathTest m (Fin.tail δ) (Fin.tail f) (fun i => hf i.succ)).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    have hfun : (fun p => pathTest (m+1) δ f t z (e.symm p)) = fun p =>
        f 0 (t⁻¹*δ 0*p.1) * pathTest m (Fin.tail δ) (Fin.tail f) p.1 z p.2 := by
      funext p
      simp [e,pathTest]
      rfl
    rw [hfun,lintegral_prod _ hprod.aemeasurable]
    have heI (x : G) :
        (∫⁻ w, f 0 (t⁻¹*δ 0*x) * pathTest m (Fin.tail δ) (Fin.tail f) x z w
          ∂Measure.pi (fun _ : Fin m => μ)) =
        f 0 (t⁻¹*δ 0*x) * chainConvolution μ m (Fin.tail f)
          (x⁻¹*chainNorm m (Fin.tail δ)*z) := by
      have hL : Measurable (pathTest m (Fin.tail δ) (Fin.tail f) x z) :=
        (measurable_pathTest m (Fin.tail δ) (Fin.tail f) (fun i => hf i.succ)).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ hL,ih (Fin.tail δ) (Fin.tail f) (fun i => hf i.succ) x]
    simp_rw [heI]
    change _ = mlconvolution (f 0) (chainConvolution μ m (Fin.tail f)) μ
      (t⁻¹*(δ 0*chainNorm m (Fin.tail δ))*z)
    rw [mlconvolution_def]
    have hM : Measurable (fun y => f 0 y * chainConvolution μ m (Fin.tail f)
      (y⁻¹*(t⁻¹*(δ 0*chainNorm m (Fin.tail δ))*z))) :=
      (hf 0).mul ((measurable_chainConvolution μ m (Fin.tail f) (fun i => hf i.succ)).comp
        (measurable_inv.mul measurable_const))
    have h := (measurePreserving_mul_left μ (t⁻¹*δ 0)).lintegral_comp hM
    calc
      _ = ∫⁻ x, f 0 ((t⁻¹*δ 0)*x) * chainConvolution μ m (Fin.tail f)
        (((t⁻¹*δ 0)*x)⁻¹*(t⁻¹*(δ 0*chainNorm m (Fin.tail δ))*z)) ∂μ := by
        apply lintegral_congr
        intro x
        congr 1
        congr 1
        group
      _ = _ := h

end PathIntegration

/-- The cyclic permutation of the actual product group, with the given
automorphism applied at the wrap-around coordinate. -/
def cycleShift (m : ℕ) (τ : MulAut G) : MulAut (Fin (m+1) → G) where
  toFun x := fun i => Fin.lastCases (τ (x 0)) (fun j => x j.succ) i
  invFun x := fun i => Fin.cases (τ.symm (x (Fin.last m))) (fun j => x j.castSucc) i
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_mul' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp] theorem cycleShift_castSucc (m : ℕ) (τ : MulAut G) (x : Fin (m+1) → G) (i : Fin m) :
    cycleShift m τ x i.castSucc = x i.succ := by simp [cycleShift]
@[simp] theorem cycleShift_last (m : ℕ) (τ : MulAut G) (x : Fin (m+1) → G) :
    cycleShift m τ x (Fin.last m) = τ (x 0) := by simp [cycleShift]

def cycleCentralizer (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G) : Subgroup (Fin (m+1) → G) :=
  fixedGroup (MulAut.conj δ * cycleShift m τ)

def chainCentralizer (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G) : Subgroup G :=
  fixedGroup (MulAut.conj (chainNorm m δ) * τ)

theorem mem_cycleCentralizer_iff {m : ℕ} (τ : MulAut G) (δ x : Fin (m+1) → G) :
    x ∈ cycleCentralizer m τ δ ↔
      (∀ i : Fin m, δ i.castSucc * x i.succ = x i.castSucc * δ i.castSucc) ∧
      δ (Fin.last m) * τ (x 0) = x (Fin.last m) * δ (Fin.last m) := by
  change δ * cycleShift m τ x * δ⁻¹ = x ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  constructor
  · intro h
    exact ⟨fun i => by simpa using congrFun h i.castSucc,
      by simpa using congrFun h (Fin.last m)⟩
  · rintro ⟨h,h'⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h'
    · simpa using h j

theorem mem_chainCentralizer_iff {m : ℕ} (τ : MulAut G) (δ : Fin (m+1) → G) (c : G) :
    c ∈ chainCentralizer m τ δ ↔ chainNorm m δ * τ c = c * chainNorm m δ := by
  change chainNorm m δ * τ c * (chainNorm m δ)⁻¹ = c ↔ _
  exact mul_inv_eq_iff_eq_mul

/-- The open chain of a potential twisted conjugator, using the prescribed
first component and solving each intermediate equation. -/
def liftConjugator : ∀ m : ℕ, (Fin (m+1) → G) → (Fin (m+1) → G) → G →
    (Fin (m+1) → G)
  | 0, _, _, c => fun _ => c
  | m+1, δ, ε, c => Fin.cons c (liftConjugator m (Fin.tail δ) (Fin.tail ε)
      ((δ 0)⁻¹*c*ε 0))

@[simp] theorem liftConjugator_zero (m : ℕ) (δ ε : Fin (m+1) → G) (c : G) :
    liftConjugator m δ ε c 0 = c := by cases m <;> simp [liftConjugator]

theorem liftConjugator_edge (m : ℕ) (δ ε : Fin (m+1) → G) (c : G) (i : Fin m) :
    δ i.castSucc * liftConjugator m δ ε c i.succ =
      liftConjugator m δ ε c i.castSucc * ε i.castSucc := by
  induction m generalizing c with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftConjugator]
      group
    · simpa [liftConjugator,Fin.tail] using
        ih (Fin.tail δ) (Fin.tail ε) ((δ 0)⁻¹*c*ε 0) j

theorem liftConjugator_last (m : ℕ) (δ ε : Fin (m+1) → G) (c : G) :
    liftConjugator m δ ε c (Fin.last m) * ε (Fin.last m) =
      δ (Fin.last m) * (chainNorm m δ)⁻¹ * c * chainNorm m ε := by
  induction m generalizing c with
  | zero => simp [liftConjugator,chainNorm]
  | succ m ih =>
    rw [show Fin.last (m+1) = (Fin.last m).succ from rfl]
    simp only [liftConjugator,Fin.cons_succ,chainNorm]
    have h := ih (Fin.tail δ) (Fin.tail ε) ((δ 0)⁻¹*c*ε 0)
    change _ * ε (Fin.last m).succ = _ at h
    rw [h]
    simp only [Fin.tail]
    group

theorem liftConjugator_unique {m : ℕ} (δ ε x : Fin (m+1) → G)
    (h : ∀ i : Fin m, δ i.castSucc * x i.succ = x i.castSucc * ε i.castSucc) :
    liftConjugator m δ ε (x 0) = x := by
  induction m with
  | zero =>
    funext i
    refine Fin.cases ?_ (fun j => Fin.elim0 j) i
    rfl
  | succ m ih =>
    have h₀ : (δ 0)⁻¹ * x 0 * ε 0 = x (Fin.succ 0) := by
      have hh := h 0
      change δ 0 * x (Fin.succ 0) = x 0 * ε 0 at hh
      rw [mul_assoc,← hh,inv_mul_cancel_left]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftConjugator]
    · simp only [liftConjugator,Fin.cons_succ,h₀]
      change liftConjugator m (Fin.tail δ) (Fin.tail ε) ((Fin.tail x) 0) j = Fin.tail x j
      rw [ih (Fin.tail δ) (Fin.tail ε) (Fin.tail x) (fun i => by simpa [Fin.tail] using h i.succ)]

/-- Complete class comparison underlying the non-inert orbital transfer. -/
theorem cycleTwistedConj_iff_chainNorm (m : ℕ) (τ : MulAut G)
    (δ ε : Fin (m+1) → G) :
    (∃ x, x⁻¹ * δ * cycleShift m τ x = ε) ↔
      ∃ c, c⁻¹ * chainNorm m δ * τ c = chainNorm m ε := by
  constructor
  · rintro ⟨x,hx⟩
    have h' : δ * cycleShift m τ x = x*ε := by
      rw [←hx]; group
    have hedge (i : Fin m) : δ i.castSucc * x i.succ = x i.castSucc * ε i.castSucc := by
      simpa using congrFun h' i.castSucc
    have hend : δ (Fin.last m)*τ (x 0) = x (Fin.last m)*ε (Fin.last m) := by
      simpa using congrFun h' (Fin.last m)
    have he := liftConjugator_last m δ ε (x 0)
    rw [liftConjugator_unique δ ε x hedge,←hend] at he
    refine ⟨x 0,?_⟩
    have hτ := mul_left_cancel (a:=δ (Fin.last m)) (by simpa [mul_assoc] using he :
        δ (Fin.last m)*τ (x 0) = δ (Fin.last m)*((chainNorm m δ)⁻¹*x 0*chainNorm m ε))
    rw [hτ]
    group
  · rintro ⟨c,hc⟩
    refine ⟨liftConjugator m δ ε c,?_⟩
    rw [mul_assoc]
    apply inv_mul_eq_iff_eq_mul.mpr
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change δ (Fin.last m) * cycleShift m τ (liftConjugator m δ ε c) (Fin.last m) =
          liftConjugator m δ ε c (Fin.last m) * ε (Fin.last m)
      rw [cycleShift_last,liftConjugator_zero,liftConjugator_last]
      have hτ : τ c = (chainNorm m δ)⁻¹*c*chainNorm m ε := by
        rw [←hc]; group
      rw [hτ]
      group
    · change δ j.castSucc * cycleShift m τ (liftConjugator m δ ε c) j.castSucc =
          liftConjugator m δ ε c j.castSucc * ε j.castSucc
      rw [cycleShift_castSucc]
      exact liftConjugator_edge m δ ε c j


theorem chainNorm_one (m : ℕ) : chainNorm m (fun _ => (1 : G)) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (1 : G)*chainNorm m (fun _ => 1) = 1
    rw [ih,mul_one]

theorem chainNorm_first (m : ℕ) (c : G) :
    chainNorm m (Fin.cons c (fun _ => 1)) = c := by
  cases m with
  | zero => rfl
  | succ m => rw [chainNorm,Fin.cons_zero,Fin.tail_cons,chainNorm_one,mul_one]

/-- Every class has the canonical one-component representative. -/
theorem cycleTwistedConj_normalForm (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G) :
    ∃ x, x⁻¹*δ*cycleShift m τ x =
      Fin.cons (chainNorm m δ) (fun _ => 1) := by
  apply (cycleTwistedConj_iff_chainNorm _ _ _ _).mpr
  exact ⟨1,by rw [chainNorm_first]; simp⟩


/-- The centralizer path is the conjugator specialization. -/
def liftCentralizer (m : ℕ) (δ : Fin (m+1) → G) (c : G) := liftConjugator m δ δ c

@[simp] theorem liftCentralizer_zero (m : ℕ) (δ : Fin (m+1) → G) (c : G) :
    liftCentralizer m δ c 0 = c := by cases m <;> simp [liftCentralizer,liftConjugator]

theorem liftCentralizer_mul (m : ℕ) (δ : Fin (m+1) → G) (c d : G) :
    liftCentralizer m δ (c*d) = liftCentralizer m δ c * liftCentralizer m δ d := by
  induction m generalizing c d with
  | zero => rfl
  | succ m ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftCentralizer,liftConjugator]
    · simp only [liftCentralizer,liftConjugator,Fin.cons_succ,Pi.mul_apply]
      rw [show (δ 0)⁻¹ * (c*d) * δ 0 =
        ((δ 0)⁻¹*c*δ 0)*((δ 0)⁻¹*d*δ 0) by group]
      exact congrFun (ih (Fin.tail δ) ((δ 0)⁻¹*c*δ 0) ((δ 0)⁻¹*d*δ 0)) j

theorem liftCentralizer_edge (m : ℕ) (δ : Fin (m+1) → G) (c : G) (i : Fin m) :
    δ i.castSucc * liftCentralizer m δ c i.succ =
      liftCentralizer m δ c i.castSucc * δ i.castSucc :=
  liftConjugator_edge m δ δ c i

theorem liftCentralizer_last (m : ℕ) (δ : Fin (m+1) → G) (c : G) :
    liftCentralizer m δ c (Fin.last m) * δ (Fin.last m) =
      δ (Fin.last m) * (chainNorm m δ)⁻¹ * c * chainNorm m δ :=
  liftConjugator_last m δ δ c

theorem liftCentralizer_mem {m : ℕ} (τ : MulAut G) (δ : Fin (m+1) → G)
    (c : chainCentralizer m τ δ) : liftCentralizer m δ c.val ∈ cycleCentralizer m τ δ := by
  rw [mem_cycleCentralizer_iff]
  refine ⟨liftCentralizer_edge m δ c.val,?_⟩
  rw [liftCentralizer_zero,liftCentralizer_last]
  have h := (mem_chainCentralizer_iff τ δ c.val).mp c.property
  have he : τ c.val = (chainNorm m δ)⁻¹*c.val*chainNorm m δ := by
    apply mul_left_cancel (a:=chainNorm m δ)
    rw [h]
    group
  rw [he]
  group

/-- The matrix path is determined by the first component whenever the
actual twisted stabilizer equations hold. -/
theorem liftCentralizer_unique {m : ℕ} (δ x : Fin (m+1) → G)
    (h : ∀ i : Fin m, δ i.castSucc * x i.succ = x i.castSucc * δ i.castSucc) :
    liftCentralizer m δ (x 0) = x :=
  liftConjugator_unique δ δ x h

theorem cycleCentralizer_head_mem {m : ℕ} (τ : MulAut G) (δ : Fin (m+1) → G)
    (x : cycleCentralizer m τ δ) : x.val 0 ∈ chainCentralizer m τ δ := by
  have h := (mem_cycleCentralizer_iff τ δ x.val).mp x.property
  have hl := liftCentralizer_unique δ x.val h.1
  rw [mem_chainCentralizer_iff]
  have he := liftCentralizer_last m δ (x.val 0)
  rw [hl,← h.2] at he
  have hτ : τ (x.val 0) = (chainNorm m δ)⁻¹ * x.val 0 * chainNorm m δ := by
    apply mul_left_cancel (a:=δ (Fin.last m))
    simpa [mul_assoc] using he
  rw [hτ]
  group

/-- Actual centralizer transport in AC I §5, (5.1): first projection is
a group isomorphism, not merely a bijection of conjugacy labels. -/
def cycleCentralizerEquiv (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G) :
    cycleCentralizer m τ δ ≃* chainCentralizer m τ δ where
  toFun x := ⟨x.val 0,cycleCentralizer_head_mem τ δ x⟩
  invFun c := ⟨liftCentralizer m δ c.val,liftCentralizer_mem τ δ c⟩
  left_inv x := Subtype.ext (liftCentralizer_unique δ x.val
    ((mem_cycleCentralizer_iff τ δ x.val).mp x.property).1)
  right_inv c := Subtype.ext (liftCentralizer_zero m δ c.val)
  map_mul' _ _ := rfl


/-- The open orbit point with independently specified last target. -/
def openOrbitPoint (m : ℕ) (δ x : Fin (m+1) → G) (z : G) : Fin (m+1) → G :=
  fun i => (x i)⁻¹ * δ i * Fin.lastCases z (fun j => x j.succ) i

theorem openOrbitPoint_succ (m : ℕ) (δ x : Fin (m+2) → G) (z : G) (i : Fin (m+1)) :
    openOrbitPoint (m+1) δ x z i.succ = openOrbitPoint m (Fin.tail δ) (Fin.tail x) z i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show (Fin.last m).succ = Fin.last (m+1) from rfl]
    simp only [openOrbitPoint,Fin.lastCases_last,Fin.tail]
    rfl
  · have h : j.castSucc.succ = j.succ.castSucc := rfl
    rw [h]
    simp only [openOrbitPoint,Fin.lastCases_castSucc,Fin.tail]
    rfl

theorem pathTest_eq_prod {W : Type*} [CommMonoid W] (m : ℕ) (δ x : Fin (m+1) → G)
    (f : Fin (m+1) → G → W) (z : G) :
    pathTest m δ f (x 0) z (Fin.tail x) =
      ∏ i : Fin (m+1), f i (openOrbitPoint m δ x z i) := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_succ]
    simp only [pathTest,Fin.prod_univ_zero,mul_one]
    unfold openOrbitPoint
    rw [show (0:Fin 1) = Fin.last 0 from rfl,Fin.lastCases_last]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp only [pathTest]
    change f 0 ((x 0)⁻¹*δ 0*x (Fin.succ 0)) * _ = _
    rw [ih]
    congr 1
    · unfold openOrbitPoint
      rw [show (0:Fin (m+2)) = (0:Fin (m+1)).castSucc from rfl,Fin.lastCases_castSucc]
    · apply Finset.prod_congr rfl
      intro i _
      rw [openOrbitPoint_succ]
      rfl

def cycleOrbitalPoint (m : ℕ) (τ : MulAut G) (δ x : Fin (m+1) → G) : Fin (m+1) → G :=
  x⁻¹*δ*cycleShift m τ x

theorem cycleOrbitalPoint_eq_open (m : ℕ) (τ : MulAut G) (δ x : Fin (m+1) → G) :
    cycleOrbitalPoint m τ δ x = openOrbitPoint m δ x (τ (x 0)) := rfl

theorem cycleOrbitalPoint_invariant (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (u : cycleCentralizer m τ δ) (x : Fin (m+1) → G) :
    cycleOrbitalPoint m τ δ (u.val*x) = cycleOrbitalPoint m τ δ x := by
  have h : δ * cycleShift m τ u.val * δ⁻¹ = u.val := u.property
  have hu := mul_inv_eq_iff_eq_mul.mp h
  unfold cycleOrbitalPoint
  rw [_root_.mul_inv_rev,map_mul]
  calc
    _ = x⁻¹*u.val⁻¹*(δ*cycleShift m τ u.val)*cycleShift m τ x := by group
    _ = _ := by rw [hu]; group

theorem chainOrbitalPoint_invariant (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (u : chainCentralizer m τ δ) (x : G) :
    (u.val*x)⁻¹*chainNorm m δ*τ (u.val*x) = x⁻¹*chainNorm m δ*τ x := by
  have hu := (mem_chainCentralizer_iff τ δ u.val).mp u.property
  rw [_root_.mul_inv_rev,map_mul]
  calc
    _ = x⁻¹*u.val⁻¹*(chainNorm m δ*τ u.val)*τ x := by group
    _ = _ := by rw [hu]; group

section Topological

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

omit [IsTopologicalGroup G] [T2Space G] in
theorem continuous_cycleShift (m : ℕ) (τ : MulAut G) (hτ : Continuous τ) :
    Continuous (cycleShift m τ) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp_rw [cycleShift_last]
    exact hτ.comp (continuous_apply 0)
  · simpa only [cycleShift_castSucc] using (continuous_apply j.succ :
      Continuous (fun x : Fin (m+1) → G => x j.succ))

theorem cycleCentralizer_closed (m : ℕ) (τ : MulAut G) (hτ : Continuous τ) (δ : Fin (m+1) → G) :
    IsClosed (cycleCentralizer m τ δ : Set (Fin (m+1) → G)) := by
  change IsClosed {x | δ*cycleShift m τ x*δ⁻¹=x}
  exact isClosed_eq ((continuous_const.mul (continuous_cycleShift m τ hτ)).mul continuous_const) continuous_id

theorem chainCentralizer_closed (m : ℕ) (τ : MulAut G) (hτ : Continuous τ) (δ : Fin (m+1) → G) :
    IsClosed (chainCentralizer m τ δ : Set G) := by
  change IsClosed {x | chainNorm m δ*τ x*(chainNorm m δ)⁻¹=x}
  exact isClosed_eq ((continuous_const.mul hτ).mul continuous_const) continuous_id

omit [T2Space G] in
theorem continuous_liftCentralizer (m : ℕ) (δ : Fin (m+1) → G) :
    Continuous (liftCentralizer m δ) := by
  induction m with
  | zero =>
    exact continuous_pi fun _ => continuous_id
  | succ m ih =>
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp_rw [liftCentralizer_zero]
      exact continuous_id
    · change Continuous (fun c : G => liftCentralizer m (Fin.tail δ) ((δ 0)⁻¹*c*δ 0) j)
      exact (continuous_apply j).comp ((ih (Fin.tail δ)).comp
        ((continuous_const.mul continuous_id).mul continuous_const))

def cycleCentralizerHomeomorph (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G) :
    cycleCentralizer m τ δ ≃ₜ* chainCentralizer m τ δ where
  toMulEquiv := cycleCentralizerEquiv m τ δ
  continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_liftCentralizer m δ).comp continuous_subtype_val).subtype_mk _

end Topological

section OrbitalIntegration
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

open TruthMines.Core.MeasureTheory.Weil
variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

def cycleOrbitalFunction {W : Type*} [CommMonoid W] (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (f : Fin (m+1) → G → W) : (Fin (m+1) → G) ⧸ cycleCentralizer m τ δ → W :=
  descend _ (fun x => ∏ i, f i (cycleOrbitalPoint m τ δ x i))
    (fun u x => by rw [cycleOrbitalPoint_invariant])

def chainOrbitalFunction (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (μ : Measure G) (f : Fin (m+1) → G → ℝ≥0∞) : G ⧸ chainCentralizer m τ δ → ℝ≥0∞ :=
  descend _ (fun x => chainConvolution μ m f (x⁻¹*chainNorm m δ*τ x))
    (fun u x => by rw [chainOrbitalPoint_invariant])

omit [MeasurableMul₂ G] [LocallyCompactSpace G] [T2Space G] in
theorem measurable_cycleOrbitalFunction {W : Type*} [CommMonoid W] [MeasurableSpace W] [MeasurableMul₂ W] (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : Fin (m+1) → G) (f : Fin (m+1) → G → W) (hf : ∀ i, Measurable (f i)) :
    Measurable (cycleOrbitalFunction m τ δ f) := by
  apply measurable_descend
  have hc : Continuous (cycleOrbitalPoint m τ δ) :=
    (continuous_inv.mul continuous_const).mul (continuous_cycleShift m τ hτ)
  exact Finset.measurable_prod _ fun i _ => (hf i).comp ((continuous_apply i).comp hc).measurable

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem measurable_chainOrbitalFunction (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : Fin (m+1) → G) (μ : Measure G) [SigmaFinite μ]
    (f : Fin (m+1) → G → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable (chainOrbitalFunction m τ δ μ f) := by
  apply measurable_descend
  exact (measurable_chainConvolution μ m f hf).comp
    ((continuous_inv.mul continuous_const).mul hτ).measurable

/-- The cyclic-product centralizer Haar is the pushforward from the
one-component twisted centralizer under the actual group isomorphism. -/
def cycleCentralizerMeasure (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (η : Measure (chainCentralizer m τ δ)) : Measure (cycleCentralizer m τ δ) :=
  η.map (cycleCentralizerHomeomorph m τ δ).symm

instance cycleCentralizerMeasure_haar (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (η : Measure (chainCentralizer m τ δ)) [η.IsHaarMeasure] :
    (cycleCentralizerMeasure m τ δ η).IsHaarMeasure := by
  unfold cycleCentralizerMeasure
  infer_instance

instance cycleCentralizerMeasure_right (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (η : Measure (chainCentralizer m τ δ)) [η.IsMulRightInvariant] :
    (cycleCentralizerMeasure m τ δ η).IsMulRightInvariant := by
  constructor
  intro u
  let e := cycleCentralizerHomeomorph m τ δ
  change Measure.map (·*u) (η.map e.symm) = η.map e.symm
  have hm : Measurable (⇑e.symm : chainCentralizer m τ δ → cycleCentralizer m τ δ) :=
    e.symm.continuous.measurable
  rw [Measure.map_map (measurable_mul_const u) hm]
  have he : ((·*u) ∘ e.symm) = e.symm ∘ (·*e u) := by
    funext v
    simp
  rw [he,← Measure.map_map hm (measurable_mul_const (e u)),
    map_mul_right_eq_self]


omit [MeasurableInv G] [LocallyCompactSpace G] [T2Space G] in
/-- The transported centralizer measure makes a first-coordinate
normalized cutoff into a cutoff in cyclic-product coordinates. -/
theorem cycleCentralizer_cutoff (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (η : Measure (chainCentralizer m τ δ)) {c : G → ℝ≥0∞} (hc : Measurable c)
    (hc₁ : ∀ x, (∫⁻ u : chainCentralizer m τ δ, c (u.val*x) ∂η) = 1)
    (x : Fin (m+1) → G) :
    (∫⁻ u : cycleCentralizer m τ δ, c ((u.val*x) 0) ∂cycleCentralizerMeasure m τ δ η) = 1 := by
  let e := cycleCentralizerHomeomorph m τ δ
  have hmc : Measurable (fun u : cycleCentralizer m τ δ => c ((u.val*x) 0)) :=
    hc.comp ((measurable_pi_apply 0).comp (measurable_subtype_coe.mul measurable_const))
  change (∫⁻ u : cycleCentralizer m τ δ, c ((u.val*x) 0) ∂η.map e.symm)=1
  have hm : Measurable (⇑e.symm : chainCentralizer m τ δ → cycleCentralizer m τ δ) :=
    e.symm.continuous.measurable
  rw [lintegral_map hmc hm]
  have he (y : chainCentralizer m τ δ) : (e.symm y).val 0 = y.val := liftCentralizer_zero m δ y.val
  simp only [Pi.mul_apply,he]
  exact hc₁ (x 0)

/-- Arthur–Clozel I §5, actual non-inert orbital integration:
any number of factors, all group points and actual Haar quotient
measures. No semisimplicity or convergence assumption is needed for
the nonnegative identity; this is the exact measured reduction, not
a matching theorem for the final inert factor. -/
theorem lintegral_cycleOrbitalFunction (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : Fin (m+1) → G) (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (chainCentralizer m τ δ)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (f : Fin (m+1) → G → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ q, cycleOrbitalFunction m τ δ f q ∂quotientMeasureLCSC (cycleCentralizer m τ δ)
      (Measure.pi fun _ : Fin (m+1) => μ) (cycleCentralizerMeasure m τ δ η)
      (cycleCentralizer_closed m τ hτ δ)) =
      ∫⁻ q, chainOrbitalFunction m τ δ μ f q ∂quotientMeasureLCSC (chainCentralizer m τ δ)
        μ η (chainCentralizer_closed m τ hτ δ) := by
  let C := chainCentralizer m τ δ
  let H := cycleCentralizer m τ δ
  let hC := chainCentralizer_closed m τ hτ δ
  let hH := cycleCentralizer_closed m τ hτ δ
  let : LocallyCompactSpace C := hC.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology C := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  let ηH := cycleCentralizerMeasure m τ δ η
  let μP := Measure.pi fun _ : Fin (m+1) => μ
  let c := (exists_normalizedCutoff C η hC).choose
  have hc := (exists_normalizedCutoff C η hC).choose_spec
  let cH (x : Fin (m+1) → G) := c (x 0)
  have hcH : Measurable cH := hc.1.comp (measurable_pi_apply 0)
  have hcH1 (x : Fin (m+1) → G) : (∫⁻ u : H,cH (u.val*x) ∂ηH)=1 :=
    cycleCentralizer_cutoff m τ δ η hc.1 hc.2 x
  have hquot : (μP.withDensity cH).map (inverseCoset H) = quotientMeasureLCSC H μP ηH hH :=
    quotientMeasureLCSC_eq_cutoff H μP ηH hH hcH hcH1
  have hmF := measurable_cycleOrbitalFunction m τ hτ δ f hf
  have hmN := measurable_chainOrbitalFunction m τ hτ δ μ f hf
  change (∫⁻ q, cycleOrbitalFunction m τ δ f q ∂quotientMeasureLCSC H μP ηH hH) =
    ∫⁻ q, chainOrbitalFunction m τ δ μ f q ∂quotientMeasureLCSC C μ η hC
  have hmF' : Measurable (fun x => cycleOrbitalFunction m τ δ f (inverseCoset H x)) :=
    hmF.comp (measurable_inverseCoset H)
  rw [← hquot,lintegral_map hmF (measurable_inverseCoset H),
    lintegral_withDensity_eq_lintegral_mul _ hcH hmF']
  have hId (x : Fin (m+1) → G) :
      cycleOrbitalFunction m τ δ f (inverseCoset H x) =
        pathTest m δ f (x 0) (τ (x 0)) (Fin.tail x) := by
    rw [cycleOrbitalFunction,descend_inverseCoset,cycleOrbitalPoint_eq_open,← pathTest_eq_prod]
  simp_rw [hId]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => G) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0
  change (∫⁻ x,cH x * pathTest m δ f (x 0) (τ (x 0)) (Fin.tail x) ∂
      Measure.pi (fun _ : Fin (m+1) => μ)) = _
  rw [(he.symm e).lintegral_map_equiv _ e.symm]
  have hfun : (fun p => cH (e.symm p) * pathTest m δ f (e.symm p 0)
      (τ (e.symm p 0)) (Fin.tail (e.symm p))) =
      fun p => c p.1 * pathTest m δ f p.1 (τ p.1) p.2 := by
    funext p
    simp [e,cH]
    rfl
  rw [hfun]
  have hmp : Measurable (fun p : G × (Fin m → G) => c p.1 * pathTest m δ f p.1 (τ p.1) p.2) :=
    (hc.1.comp measurable_fst).mul ((measurable_pathTest m δ f hf).comp
      (measurable_fst.prodMk ((hτ.measurable.comp measurable_fst).prodMk measurable_snd)))
  rw [lintegral_prod _ hmp.aemeasurable]
  have hInner (t : G) :
      (∫⁻ x,c t * pathTest m δ f t (τ t) x ∂Measure.pi (fun _ : Fin m => μ)) =
        c t * chainConvolution μ m f (t⁻¹*chainNorm m δ*τ t) := by
    have hme : Measurable (pathTest m δ f t (τ t)) :=
      (measurable_pathTest m δ f hf).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lintegral_const_mul _ hme,lintegral_pathTest μ m δ f hf]
  simp_rw [hInner]
  have hmN' : Measurable (fun x => chainOrbitalFunction m τ δ μ f (inverseCoset C x)) :=
    hmN.comp (measurable_inverseCoset C)
  rw [quotientMeasureLCSC,lintegral_map hmN (measurable_inverseCoset C),
    lintegral_withDensity_eq_lintegral_mul _ hc.1 hmN']
  simp [chainOrbitalFunction,descend_inverseCoset,c]

end OrbitalIntegration

section Complex
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

/-- The iterated usual multiplicative Bochner convolution, for the
same order of matrix factors as the nonnegative convolution. -/
def chainComplexConvolution (μ : Measure G) : ∀ m : ℕ, (Fin (m+1) → G → ℂ) → G → ℂ
  | 0, f => f 0
  | m+1, f => fun z => ∫ y, f 0 y * chainComplexConvolution μ m (Fin.tail f) (y⁻¹*z) ∂μ

theorem measurable_chainComplexConvolution (μ : Measure G) [SigmaFinite μ]
    (m : ℕ) (f : Fin (m+1) → G → ℂ) (hf : ∀ i, Measurable (f i)) :
    Measurable (chainComplexConvolution μ m f) := by
  induction m with
  | zero => exact hf 0
  | succ m ih =>
    have hm : Measurable (fun p : G × G => f 0 p.2 * chainComplexConvolution μ m
      (Fin.tail f) (p.2⁻¹*p.1)) :=
      ((hf 0).comp measurable_snd).mul ((ih (Fin.tail f) (fun i => hf i.succ)).comp
        (measurable_snd.inv.mul measurable_fst))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableInv G] in
/-- The actual complex chain integral reduces to convolution whenever
the chain integrand is integrable. The inner Fubini hypothesis follows
from integrability of the original product, even at zeros. -/
theorem integral_pathTest (μ : Measure G) [SigmaFinite μ] [IsMulLeftInvariant μ]
    (m : ℕ) (δ : Fin (m+1) → G)
    (f : Fin (m+1) → G → ℂ) (hf : ∀ i, Measurable (f i)) (t z : G)
    (hI : Integrable (pathTest m δ f t z) (Measure.pi (fun _ : Fin m => μ))) :
    (∫ x, pathTest m δ f t z x ∂Measure.pi (fun _ : Fin m => μ)) =
      chainComplexConvolution μ m f (t⁻¹ * chainNorm m δ * z) := by
  induction m generalizing t with
  | zero => simp [pathTest,chainComplexConvolution,chainNorm,measureReal_def]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => G) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0
    let pF (p : G × (Fin m → G)) :=
      f 0 (t⁻¹*δ 0*p.1) * pathTest m (Fin.tail δ) (Fin.tail f) p.1 z p.2
    have hfun : (pathTest (m+1) δ f t z ∘ e.symm) = pF := by
      funext p
      simp [e,pathTest,pF]
      exact Or.inl rfl
    have heμ := (he.symm e).map_eq
    have hIp : Integrable pF (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
      rw [← hfun]
      exact ((heμ.symm ▸ hI : Integrable _ (Measure.map e.symm _))).comp_measurable e.symm.measurable
    rw [← he.symm e |>.integral_comp']
    change (∫ x, (pathTest (m+1) δ f t z ∘ e.symm) x ∂
      (μ.prod (Measure.pi fun _ : Fin m => μ))) = _
    rw [hfun,integral_prod pF hIp]
    have hIae := hIp.prod_right_ae
    calc
      _ = ∫ x, f 0 (t⁻¹*δ 0*x) * chainComplexConvolution μ m (Fin.tail f)
          (x⁻¹*chainNorm m (Fin.tail δ)*z) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hIae] with x hx
        change (∫ y, f 0 (t⁻¹*δ 0*x) * pathTest m (Fin.tail δ) (Fin.tail f) x z y
          ∂Measure.pi (fun _ : Fin m => μ)) = _
        rw [integral_const_mul]
        by_cases h0 : f 0 (t⁻¹*δ 0*x) = 0
        · simp [h0]
        · have hp := hx.const_mul (f 0 (t⁻¹*δ 0*x))⁻¹
          have htail : Integrable (pathTest m (Fin.tail δ) (Fin.tail f) x z)
              (Measure.pi (fun _ : Fin m => μ)) := by
            simpa [pF,← mul_assoc,h0] using hp
          rw [ih (Fin.tail δ) (Fin.tail f) (fun i => hf i.succ) x htail]
      _ = _ := by
        change _ = ∫ y, f 0 y * chainComplexConvolution μ m (Fin.tail f)
          (y⁻¹*(t⁻¹*(δ 0*chainNorm m (Fin.tail δ))*z)) ∂μ
        have h := (measurePreserving_mul_left μ (t⁻¹*δ 0)).integral_comp
          ((MeasurableEquiv.mulLeft (t⁻¹*δ 0)).measurableEmbedding)
          (fun y => f 0 y * chainComplexConvolution μ m (Fin.tail f)
            (y⁻¹*(t⁻¹*(δ 0*chainNorm m (Fin.tail δ))*z)))
        calc
          _ = ∫ y, f 0 ((t⁻¹*δ 0)*y) * chainComplexConvolution μ m (Fin.tail f)
              (((t⁻¹*δ 0)*y)⁻¹*(t⁻¹*(δ 0*chainNorm m (Fin.tail δ))*z)) ∂μ := by
            apply integral_congr_ae
            apply Filter.Eventually.of_forall
            intro y
            group
          _ = _ := h

end Complex

section ComplexOrbital
variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

open TruthMines.Core.MeasureTheory.Weil
variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G]


def chainOrbitalComplex (m : ℕ) (τ : MulAut G) (δ : Fin (m+1) → G)
    (μ : Measure G) (f : Fin (m+1) → G → ℂ) : G ⧸ chainCentralizer m τ δ → ℂ :=
  descend _ (fun x => chainComplexConvolution μ m f (x⁻¹*chainNorm m δ*τ x))
    (fun u x => by rw [chainOrbitalPoint_invariant])


omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem measurable_chainOrbitalComplex (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : Fin (m+1) → G) (μ : Measure G) [SigmaFinite μ]
    (f : Fin (m+1) → G → ℂ) (hf : ∀ i, Measurable (f i)) :
    Measurable (chainOrbitalComplex m τ δ μ f) := by
  apply measurable_descend
  exact (measurable_chainComplexConvolution μ m f hf).comp
    ((continuous_inv.mul continuous_const).mul hτ).measurable

/-- Arthur–Clozel I §5, actual complex orbital reduction. Fubini and
absolute integrability on the original quotient are sufficient; the
one-component convolution is also integrable on its actual quotient. -/
theorem integral_cycleOrbitalComplex (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : Fin (m+1) → G) (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (chainCentralizer m τ δ)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (f : Fin (m+1) → G → ℂ) (hf : ∀ i, Measurable (f i))
    (hI : Integrable (cycleOrbitalFunction m τ δ f) (quotientMeasureLCSC (cycleCentralizer m τ δ)
      (Measure.pi fun _ : Fin (m+1) => μ) (cycleCentralizerMeasure m τ δ η)
      (cycleCentralizer_closed m τ hτ δ))) :
    Integrable (chainOrbitalComplex m τ δ μ f) (quotientMeasureLCSC (chainCentralizer m τ δ)
      μ η (chainCentralizer_closed m τ hτ δ)) ∧
    (∫ q, cycleOrbitalFunction m τ δ f q ∂quotientMeasureLCSC (cycleCentralizer m τ δ)
      (Measure.pi fun _ : Fin (m+1) => μ) (cycleCentralizerMeasure m τ δ η)
      (cycleCentralizer_closed m τ hτ δ)) =
      ∫ q, chainOrbitalComplex m τ δ μ f q ∂quotientMeasureLCSC (chainCentralizer m τ δ)
        μ η (chainCentralizer_closed m τ hτ δ) := by
  let C := chainCentralizer m τ δ
  let H := cycleCentralizer m τ δ
  let hC := chainCentralizer_closed m τ hτ δ
  let hH := cycleCentralizer_closed m τ hτ δ
  let : LocallyCompactSpace C := hC.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology C := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology H := Topology.IsInducing.subtypeVal.secondCountableTopology
  let ηH := cycleCentralizerMeasure m τ δ η
  let μP := Measure.pi fun _ : Fin (m+1) => μ
  obtain ⟨c,hc,hcfin,hc1⟩ := exists_finite_normalizedCutoff C η hC
  let cH (x : Fin (m+1) → G) := c (x 0)
  have hcH : Measurable cH := hc.comp (measurable_pi_apply 0)
  have hcH1 (x : Fin (m+1) → G) : (∫⁻ u : H,cH (u.val*x) ∂ηH)=1 :=
    cycleCentralizer_cutoff m τ δ η hc hc1 x
  have hquotH : (μP.withDensity cH).map (inverseCoset H) = quotientMeasureLCSC H μP ηH hH :=
    quotientMeasureLCSC_eq_cutoff H μP ηH hH hcH hcH1
  have hquotC : (μ.withDensity c).map (inverseCoset C) = quotientMeasureLCSC C μ η hC :=
    quotientMeasureLCSC_eq_cutoff C μ η hC hc hc1
  have hmF := measurable_cycleOrbitalFunction m τ hτ δ f hf
  have hmN := measurable_chainOrbitalComplex m τ hτ δ μ f hf
  have hFfin : ∀ᵐ x ∂μP, cH x < ∞ := Filter.Eventually.of_forall fun x => hcfin _
  have hNfin : ∀ᵐ x ∂μ, c x < ∞ := Filter.Eventually.of_forall hcfin
  have hId (x : Fin (m+1) → G) :
      cycleOrbitalFunction m τ δ f (inverseCoset H x) =
        pathTest m δ f (x 0) (τ (x 0)) (Fin.tail x) := by
    rw [cycleOrbitalFunction,descend_inverseCoset,cycleOrbitalPoint_eq_open,← pathTest_eq_prod]
  have hIMap : Integrable (cycleOrbitalFunction m τ δ f) ((μP.withDensity cH).map (inverseCoset H)) := by
    rw [hquotH]
    exact hI
  have hIWeighted := (integrable_withDensity_iff_integrable_smul' hcH hFfin).mp
    (hIMap.comp_measurable (measurable_inverseCoset H))
  have hIPath : Integrable (fun x => (cH x).toReal • pathTest m δ f
      (x 0) (τ (x 0)) (Fin.tail x)) μP := by
    simpa only [Function.comp_apply,hId] using hIWeighted
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => G) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0
  let pF (p : G × (Fin m → G)) := (c p.1).toReal • pathTest m δ f p.1 (τ p.1) p.2
  have hfun : ((fun x => (cH x).toReal • pathTest m δ f (x 0) (τ (x 0)) (Fin.tail x)) ∘ e.symm)
      = pF := by
    funext p
    simp [e,pF,cH]
    exact Or.inl rfl
  have heμ := (he.symm e).map_eq
  have hIp : Integrable pF (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    rw [← hfun]
    exact ((heμ.symm ▸ hIPath : Integrable _ (Measure.map e.symm _))).comp_measurable e.symm.measurable
  have hae : (fun t => ∫ x,pF (t,x) ∂Measure.pi (fun _ : Fin m => μ)) =ᵐ[μ]
    (fun t => (c t).toReal • chainComplexConvolution μ m f (t⁻¹*chainNorm m δ*τ t)) := by
    filter_upwards [hIp.prod_right_ae] with t ht
    change (∫ x,(c t).toReal • pathTest m δ f t (τ t) x ∂
      Measure.pi (fun _ : Fin m => μ)) = _
    rw [integral_smul]
    by_cases h0 : (c t).toReal = 0
    · simp [h0]
    · have htail : Integrable (pathTest m δ f t (τ t)) (Measure.pi fun _ : Fin m => μ) := by
        have hi := ht.smul ((c t).toReal)⁻¹
        change Integrable (fun x => ((c t).toReal)⁻¹ •
          ((c t).toReal • pathTest m δ f t (τ t) x)) _ at hi
        simpa only [smul_smul,inv_mul_cancel₀ h0,one_smul] using hi
      rw [integral_pathTest μ m δ f hf t (τ t) htail]
  have hIInner := hIp.integral_prod_left.congr hae
  have hIWeightedC : Integrable (fun t => (c t).toReal •
      chainOrbitalComplex m τ δ μ f (inverseCoset C t)) μ := by
    simpa [chainOrbitalComplex,descend_inverseCoset] using hIInner
  have hIC := (integrable_withDensity_iff_integrable_smul' hc hNfin).mpr hIWeightedC
  constructor
  · rw [← hquotC]
    exact (integrable_map_measure hmN.aestronglyMeasurable
      (measurable_inverseCoset C).aemeasurable).mpr hIC
  · change (∫ q, cycleOrbitalFunction m τ δ f q ∂quotientMeasureLCSC H μP ηH hH) =
      ∫ q, chainOrbitalComplex m τ δ μ f q ∂quotientMeasureLCSC C μ η hC
    rw [← hquotH,integral_map (measurable_inverseCoset H).aemeasurable hmF.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hcH hFfin]
    simp_rw [hId]
    rw [← (he.symm e).integral_comp']
    change (∫ p, ((fun x => (cH x).toReal • pathTest m δ f (x 0) (τ (x 0))
      (Fin.tail x)) ∘ e.symm) p ∂(μ.prod (Measure.pi fun _ : Fin m => μ))) = _
    rw [hfun,integral_prod pF hIp,integral_congr_ae hae,← hquotC,
      integral_map (measurable_inverseCoset C).aemeasurable hmN.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hc hNfin]
    simp [chainOrbitalComplex,descend_inverseCoset]

/-- Exact absolute integrability criterion on the original product
orbital quotient, in terms of the single-component nonnegative
convolution of the absolute values. -/
theorem integrable_cycleOrbitalComplex_iff (m : ℕ) (τ : MulAut G) (hτ : Continuous τ)
    (δ : Fin (m+1) → G) (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure (chainCentralizer m τ δ)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (f : Fin (m+1) → G → ℂ) (hf : ∀ i, Measurable (f i)) :
    Integrable (cycleOrbitalFunction m τ δ f) (quotientMeasureLCSC (cycleCentralizer m τ δ)
      (Measure.pi fun _ : Fin (m+1) => μ) (cycleCentralizerMeasure m τ δ η)
      (cycleCentralizer_closed m τ hτ δ)) ↔
      (∫⁻ q, chainOrbitalFunction m τ δ μ
        (fun i x => ‖f i x‖ₑ) q ∂quotientMeasureLCSC (chainCentralizer m τ δ)
          μ η (chainCentralizer_closed m τ hτ δ)) < ∞ := by
  have he : (fun q => ‖cycleOrbitalFunction m τ δ f q‖ₑ) =
      cycleOrbitalFunction m τ δ (fun i x => ‖f i x‖ₑ) := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj (cycleCentralizer m τ δ) q
    simp only [cycleOrbitalFunction,descend_inverseCoset]
    induction (Finset.univ : Finset (Fin (m+1))) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi,Finset.prod_insert hi,enorm_mul,ih]
  rw [Integrable,HasFiniteIntegral,he,
    lintegral_cycleOrbitalFunction m τ hτ δ μ η _ (fun i => (hf i).enorm)]
  exact and_iff_right (measurable_cycleOrbitalFunction m τ hτ δ f hf).aestronglyMeasurable


end ComplexOrbital


end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.ProductOrbital
