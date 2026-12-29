module

public import TruthMines.Results.GeometricFractions.Coefficients
public import TruthMines.Results.GeometricFractions.Lifting
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Transporting a polynomial relation to the moving tails
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open MvPolynomial

variable {a : ℤ} {K I : Type} [Field K] [Fintype I] {d : I → ℕ}

theorem eval_basis {P : MvPolynomial I K} (hp : InBox d P) (σ : K →+* ℝ) (x : I → ℝ) :
    eval₂Hom σ x P = ∑ s : Index d, σ (P.coeff s.exp) * ∏ i, x i ^ s.exp i := by
  rw [show eval₂Hom σ x P = _ from eval₂_eq' σ x P]
  refine Eq.trans ?_ (sum_image (s := (univ : Finset (Index d)))
    (f := fun m => σ (P.coeff m) * ∏ i, x i ^ m i) Index.inj.injOn)
  apply sum_subset
  · intro s hs
    exact mem_image.mpr ⟨⟨s,inBox_iff.mp hp s hs⟩,mem_univ _,rfl⟩
  · intro s _ hs
    simp [not_ne_iff.mp (mt mem_support_iff.mpr hs)]

omit [Fintype I] in
theorem of_coeffs {P : MvPolynomial I K} (hp : InBox d P)
    (he : ∀ s : Index d, P.coeff s.exp = 0) : P = 0 := by
  refine eq_zero_iff.mpr fun s => ?_
  by_contra hn
  exact hn (he ⟨s,inBox_iff.mp hp s (mem_support_iff.mpr hn)⟩)

variable [CharZero K] {r : Root a K} {b : Pattern I K} {U : ℕ → ℝ}
  (w : Window r.σ b) {A : ℕ → I → Frame K} {v : I → ℝ}

structure Transport (w : Window r.σ b) (U : ℕ → ℝ) (A : ℕ → I → Frame K) (v : I → ℝ) : Prop where
  regular : ∀ n i, (A n i).det ≠ 0
  growth : ∀ i, ModerateFrame r U (fun n => A n i)
  equation : ∀ n i, ((A n i).map r.σ).low (w.x 0 i n) * v i =
    ((A n i).map r.σ).high (w.x 0 i n)

omit [CharZero K] in
theorem Window.pull_relation (hv : Transport w U A v)
    {P : MvPolynomial I K} (hd : InBox d P) (hp : eval₂Hom r.σ v P = 0) :
    w.Relation (fun n (s : Index d) => (pull d (A n) P).coeff s.exp) := by
  intro n
  have e := eval_basis (pull_box (A n) hd) r.σ (fun i => w.x 0 i n)
  rw [← show eval₂Hom r.σ (fun i => w.x 0 i n) (pull d (A n) P) =
    ∑ s : Index d, r.σ ((pull d (A n) P).coeff s.exp) * w.powers s n from e]
  exact (eval_pull r.σ (A n) _ v (hv.equation n) hd).trans (by rw [hp,mul_zero])

theorem Window.no_relation (hr : Generated r) (hd : Distinct r.σ b.t)
    (hu : UnitScale r (w.z 0) U) (hv : Transport w U A v)
    (P : MvPolynomial I K) (hp : eval₂Hom r.σ v P = 0) : P = 0 := by
  let d (i : I) := P.degreeOf i
  let F (n : ℕ) := pull d (A n) P
  have hf (n : ℕ) : InBox d (F n) := pull_box _ (inBox_self P)
  let c (n : ℕ) (s : Index d) := (F n).coeff s.exp
  have hc : w.Relation c := w.pull_relation hv (inBox_self P) hp
  obtain ⟨B,hB⟩ := Moderate.uniform (F := c) hu.ge (fun s =>
    moderate_pull hr hu.ge hv.growth d P s.exp)
  obtain ⟨n,hn⟩ := (w.lift hr hd hu hc hB).exists
  by_contra he
  exact pull_ne _ (hv.regular n) (inBox_self P) he
    (of_coeffs (hf n) fun s => congrFun hn s)

theorem Window.independent (hr : Generated r) (hd : Distinct r.σ b.t)
    (hu : UnitScale r (w.z 0) U) (hv : Transport w U A v) :
    AlgebraicIndependent ℚ v := by
  rw [algebraicIndependent_iff]
  intro P hp
  apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rw [map_zero]
  apply w.no_relation hr hd hu hv
  have he : (eval₂Hom r.σ v).comp (MvPolynomial.map (algebraMap ℚ K)) =
      (aeval v : MvPolynomial I ℚ →ₐ[ℚ] ℝ).toRingHom := by
    ext i <;> simp
  exact (DFunLike.congr_fun he P).trans hp

end TruthMines.GeometricFractions
