module

public import TruthMines.Results.LefschetzPrimitiveLifting.Statement
import Mathlib.Tactic.Ring

/-!
# Satisfiability check for both branches of the signed primitive dichotomy

This checks instances independently of the proof of the result. The two
choices are full rational matrices and rational matrices preserving the
weight filtration. Both extend to every tensor power, with the same
Poincaré form and the same ambient Lefschetz triple.
-/

set_option autoImplicit false
noncomputable section
open LinearMap Module TruthMines.Results.LefschetzPrimitiveLifting
open scoped TensorProduct Matrix
namespace TruthMines.Results.LefschetzPrimitiveLifting.Model

section Matrices

variable {K U J : Type*} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
  [Module ℚ U] [IsScalarTower ℚ K U] [Fintype J] [DecidableEq J]

def RatEntry (v : K) := ∃ q : ℚ, v = (q : K)

omit [CharZero K] in
theorem ratZero : RatEntry (0 : K) := ⟨0, Rat.cast_zero.symm⟩
omit [CharZero K] in
theorem ratOne : RatEntry (1 : K) := ⟨1, Rat.cast_one.symm⟩
theorem ratAdd {a b : K} (ha : RatEntry a) (hb : RatEntry b) : RatEntry (a+b) := by
  obtain ⟨q,rfl⟩ := ha
  obtain ⟨r,rfl⟩ := hb
  exact ⟨q+r,(Rat.cast_add _ _).symm⟩
theorem ratMul {a b : K} (ha : RatEntry a) (hb : RatEntry b) : RatEntry (a*b) := by
  obtain ⟨q,rfl⟩ := ha
  obtain ⟨r,rfl⟩ := hb
  exact ⟨q*r,(Rat.cast_mul _ _).symm⟩
theorem ratSum {I : Type*} [Fintype I] {x : I → K} (hx : ∀ i, RatEntry (x i)) :
    RatEntry (∑ i, x i) := by
  unfold RatEntry at *
  choose q hq using hx
  exact ⟨∑ i, q i, by rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun i _ => hq i⟩

def Allowed (all : Bool) (w : J → ℤ) (M : Matrix J J K) :=
  ∀ i j, RatEntry (M i j) ∧ (all = false → w i < w j → M i j = 0)

def table (b : Basis J K U) (all : Bool) (w : J → ℤ) : Subalgebra ℚ (End K U) where
  carrier := {a | Allowed all w (toMatrix b b a)}
  zero_mem' := by
    change Allowed all w (toMatrix b b 0)
    rw [map_zero]
    exact fun _ _ => ⟨ratZero, fun _ _ => rfl⟩
  add_mem' := by
    intro a c ha hc
    change Allowed all w (toMatrix b b (a+c))
    rw [map_add]
    intro i j
    exact ⟨ratAdd (ha i j).1 (hc i j).1, fun hv h => by rw [Matrix.add_apply,
      (ha i j).2 hv h, (hc i j).2 hv h, add_zero]⟩
  mul_mem' := by
    intro a c ha hc
    change Allowed all w (toMatrix b b (a*c))
    rw [toMatrix_mul]
    intro i j
    rw [Matrix.mul_apply]
    refine ⟨ratSum (fun k => ratMul (ha i k).1 (hc k j).1), ?_⟩
    intro hv h
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge (w i) (w k) with h'|h'
    · rw [(ha i k).2 hv h', zero_mul]
    · rw [(hc k j).2 hv (lt_of_le_of_lt h' h), mul_zero]
  algebraMap_mem' := by
    intro q
    change Allowed all w (toMatrix b b (algebraMap ℚ (End K U) q))
    rw [Algebra.algebraMap_eq_smul_one, ← Rat.cast_smul_eq_qsmul K, map_smul, toMatrix_one]
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split
    · subst j
      exact ⟨by rw [mul_one]; exact ⟨q,rfl⟩, fun _ h => (lt_irrefl _ h).elim⟩
    · rw [mul_zero]
      exact ⟨ratZero, fun _ _ => rfl⟩

section Pairing
omit [CharZero K] [Module ℚ U] [IsScalarTower ℚ K U]
variable (b : Basis J K U) (τ : J → J)

def adj : End K (End K U) where
  toFun a := (toMatrix b b).symm (Matrix.of fun i j => toMatrix b b a (τ j) (τ i))
  map_add' a c := by
    apply (toMatrix b b).injective
    ext i j
    simp only [map_add, LinearEquiv.apply_symm_apply, Matrix.of_apply, Matrix.add_apply]
  map_smul' r a := by
    apply (toMatrix b b).injective
    ext i j
    simp only [map_smul, LinearEquiv.apply_symm_apply, RingHom.id_apply,
      Matrix.of_apply, Matrix.smul_apply]

theorem adj_apply (a : End K U) (i j : J) :
    toMatrix b b (adj b τ a) i j = toMatrix b b a (τ j) (τ i) := by
  simp [adj]

def form : LinearMap.BilinForm K U :=
  LinearMap.mk₂ K (fun x y => ∑ i, b.repr x (τ i) * b.repr y i)
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_assoc])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_left_comm])

theorem eval_right (x : U) (i : J) : form b τ x (b i) = b.repr x (τ i) := by
  simp [form, Finsupp.single_apply]

variable (hi : Function.Involutive τ)
include hi

theorem symmetric (x y : U) : form b τ y x = form b τ x y := by
  have hf : (form b τ).flip = form b τ := by
    apply LinearMap.BilinForm.ext_basis b
    intro i j
    change form b τ (b j) (b i) = form b τ (b i) (b j)
    rw [eval_right, eval_right, Basis.repr_self, Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    have hh : j = τ i ↔ i = τ j :=
      ⟨fun h => by rw [h, hi i], fun h => by rw [h, hi j]⟩
    simp only [hh]
  exact LinearMap.congr_fun (LinearMap.congr_fun hf x) y

theorem perfect : (form b τ).Nondegenerate := by
  have ht (x : U) (hx : ∀ y, form b τ x y = 0) : x = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    have hu := hx (b (τ i))
    rw [eval_right, hi i] at hu
    exact hu
  exact ⟨ht, fun x hx => ht x fun y => (symmetric b τ hi y x).trans (hx y)⟩

theorem adjoint_pair (a : End K U) : IsAdjointPair (form b τ) (form b τ) a (adj b τ a) := by
  have ha : (form b τ).compLeft a = (form b τ).compRight (adj b τ a) := by
    apply LinearMap.BilinForm.ext_basis b
    intro i j
    change form b τ (a (b i)) (b j) = form b τ (b i) (adj b τ a (b j))
    rw [symmetric b τ hi (adj b τ a (b j)), eval_right, eval_right]
    rw [← toMatrix_apply, ← toMatrix_apply, adj_apply, hi i]
  exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun ha x) y

end Pairing

end Matrices

section Grading

variable {K U J : Type*} [Field K] [CharZero K] [AddCommGroup U] [Module K U]
  [Module ℚ U] [IsScalarTower ℚ K U] [Fintype J] [DecidableEq J]
  {all : Bool} {w : J → ℤ} {τ : J → J} {n : ℕ} (b : Basis J K U) {h e : End K U}

theorem grading_of_diagonal (all : Bool)
    (hh : toMatrix b b h = Matrix.diagonal (fun i => (w i : K))) :
    rationalGrading (table b all w) h := by
  let I := Finset.univ.image w
  let a (t : ℤ) (i : J) : K := if w i = t then 1 else 0
  let p (t : ℤ) := (toMatrix b b).symm (Matrix.diagonal (a t))
  have hp (t : ℤ) : toMatrix b b (p t) = Matrix.diagonal (a t) :=
    LinearEquiv.apply_symm_apply _ _
  refine ⟨I, p, ?_, ?_⟩
  · apply (toMatrix b b).injective
    rw [map_sum, toMatrix_one]
    ext i j
    by_cases h : i = j
    · subst j
      have hm : w i ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      simp [Matrix.sum_apply, hp, a, hm]
    · simp [Matrix.sum_apply, hp, h]
  intro t _
  refine ⟨?_, ?_, ?_⟩
  · change Allowed all w (toMatrix b b (p t))
    rw [hp]
    intro i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact ⟨by unfold a; split; exact ratOne; exact ratZero, fun _ h => (lt_irrefl _ h).elim⟩
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact ⟨ratZero, fun _ _ => rfl⟩
  · apply (toMatrix b b).injective
    rw [toMatrix_mul, hh, hp, map_smul, hp, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [a]; split <;> simp_all
    · simp [Matrix.diagonal_apply_ne _ hij]
  · apply (toMatrix b b).injective
    rw [toMatrix_mul, hh, hp, map_smul, hp, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [a]; split <;> simp_all
    · simp [Matrix.diagonal_apply_ne _ hij]

omit [Module ℚ U] [IsScalarTower ℚ K U] in
theorem pure_even (hh : toMatrix b b h = Matrix.diagonal (fun i => (w i : K)))
    (hp : ∀ j, parity n (w j) = 1) (t : ℤ) (v : U) (hv : h v = (t : K) • v) :
    (1 : End K U) v = parity n t • v := by
  by_cases he : parity n t = 1
  · rw [he, one_smul, Module.End.one_apply]
  have hz : v = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    have hh' := congrFun (toMatrix_mulVec_repr b b h v) i
    rw [hh, Matrix.mulVec_diagonal, hv, map_smul] at hh'
    change (w i : K) * b.repr v i = (t : K) * b.repr v i at hh'
    have hn : w i ≠ t := fun h => he (h ▸ hp i)
    have h0 : ((w i : K) - (t : K)) * b.repr v i = 0 := by rw [sub_mul, hh', sub_self]
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hn))
  rw [hz, map_zero, smul_zero]

theorem make_system (hi : Function.Involutive τ) (hw : ∀ i, w (τ i) = -w i)
    (hp : ∀ i, parity n (w i) = 1)
    (hh : toMatrix b b h = Matrix.diagonal (fun i => (w i : K)))
    (he : e ∈ table b all w) (hd : adj b τ e = e) :
    Correspondences n (table b all w) h e 1 (adj b τ) := by
  refine ⟨grading_of_diagonal b all hh, he, ?_, pure_even b hh hp,
    ⟨form b τ, perfect b τ hi, symmetric b τ hi, adjoint_pair b τ hi⟩, ?_, hd, ?_⟩
  · intro a ha
    rw [trace_eq_matrix_trace K b]
    exact ratSum (fun i => (ha i i).1)
  · apply (toMatrix b b).injective
    ext i j
    rw [adj_apply, map_neg, Matrix.neg_apply, hh, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    simp only [hi.injective.eq_iff]
    by_cases h : i = j
    · subst j
      simp [hw]
    · simp [h,Ne.symm h]
  · intro a ha
    refine ⟨?_, by rw [one_mul, mul_one]⟩
    intro i j
    rw [adj_apply]
    exact ⟨(ha _ _).1, fun h ht => (ha _ _).2 h (by rw [hw,hw]; omega)⟩

end Grading

section String

def wt (i : Bool) : ℤ := if i then 1 else -1

variable (K : Type*) [Field K]

abbrev V := Bool → K
abbrev b := Pi.basisFun K Bool

def H : End K (V K) where
  toFun x i := (wt i : K) * x i
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def E : End K (V K) where
  toFun x i := if i then x false else 0
  map_add' _ _ := by ext i; cases i <;> simp
  map_smul' _ _ := by ext i; cases i <;> simp

def F : End K (V K) where
  toFun x i := if i then 0 else x true
  map_add' _ _ := by ext i; cases i <;> simp
  map_smul' _ _ := by ext i; cases i <;> simp

theorem sl :
    H K * E K - E K * H K = (2 : K) • E K ∧
    H K * F K - F K * H K = (-2 : K) • F K ∧
    E K * F K - F K * E K = H K := by
  refine ⟨?_,?_,?_⟩ <;> ext v i <;> cases i <;>
    simp [H,E,F,wt, Module.End.mul_apply] <;> ring

theorem mat_H :
    toMatrix (b K) (b K) (H K) = Matrix.diagonal (fun i => (wt i : K)) := by
  ext i j
  cases i <;> cases j <;> simp [b, H, toMatrix'_apply]

def D := adj (b K) Bool.not

theorem adj_E : D K (E K) = E K := by
  apply (toMatrix (b K) (b K)).injective
  ext i j
  rw [D, adj_apply]
  cases i <;> cases j <;> simp [b,E,toMatrix'_apply]

variable [CharZero K]

abbrev R (all : Bool) := table (b K) all wt

theorem mem_E (all : Bool) : E K ∈ R K all := by
  intro i j
  cases i <;> cases j <;>
    simp [b,E,toMatrix'_apply,wt,ratOne,ratZero]

theorem mem_F (all : Bool) : F K ∈ R K all ↔ all = true := by
  constructor
  · intro hf
    by_contra h
    have h0 := (hf false true).2 (by cases all <;> simp_all) (by decide)
    simp [b,F,toMatrix'_apply] at h0
  · rintro rfl i j
    cases i <;> cases j <;> simp [b,F,toMatrix'_apply,ratOne,ratZero]

theorem base (all : Bool) : Correspondences 1 (R K all) (H K) (E K) 1 (D K) :=
  make_system (b K) (τ := Bool.not) (by intro i; cases i <;> rfl)
    (fun i => by cases i <;> decide) (fun i => by cases i <;> decide)
    (mat_H K) (mem_E K all) (adj_E K)

end String

section Words

abbrev Word (m : ℕ) := Fin m → Bool
def weight {m : ℕ} (x : Word m) : ℤ := ∑ i, wt (x i)
def rev {m : ℕ} (x : Word m) : Word m := fun i => !(x i)

variable {m : ℕ}

theorem flip_weight (x : Word m) : weight (rev x) = -weight x := by
  simp only [weight, rev, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> decide

theorem perm_weight (x : Word m) (σ : Equiv.Perm (Fin m)) :
    weight (x ∘ σ) = weight x := Equiv.sum_comp σ (fun i => wt (x i))

theorem word_even (x : Word m) : ∃ k : ℤ, (m : ℤ) + weight x = 2*k := by
  refine ⟨∑ i, (if x i then 1 else 0), ?_⟩
  rw [weight, ← show (∑ _ : Fin m, (1 : ℤ)) = m by simp, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> decide

def off (i : Fin m) (x y : Word m) := ∀ j, j ≠ i → x j = y j
instance (i : Fin m) (x y : Word m) : Decidable (off i x y) := by unfold off; infer_instance

theorem update_off (i : Fin m) (x y : Word m) (t : Bool) :
    Function.update x i t = y ↔ off i x y ∧ t = y i := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => (Function.update_of_ne hj t x).symm, (Function.update_self i t x).symm⟩
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hj : j = i
    · rw [hj,Function.update_self]
    · rw [Function.update_of_ne hj, h j hj]

theorem off.flip {i : Fin m} {x y : Word m} (h : off i x y) : off i (rev y) (rev x) :=
  fun j hj => congrArg Bool.not (h j hj).symm

theorem off_rev (i : Fin m) (x y : Word m) : off i (rev y) (rev x) ↔ off i x y := by
  exact ⟨fun h j hj => by simpa [rev] using congrArg Bool.not (h j hj).symm, off.flip⟩

theorem off.weights {i : Fin m} {x y : Word m} (h : off i x y) :
    weight x - wt (x i) = weight y - wt (y i) := by
  have he : ∑ j ∈ Finset.univ.erase i, wt (x j) = ∑ j ∈ Finset.univ.erase i, wt (y j) :=
    Finset.sum_congr rfl fun j hj => congrArg wt (h j (Finset.mem_erase.mp hj).1)
  unfold weight
  rw [← Finset.sum_erase_add _ (fun j => wt (x j)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => wt (y j)) (Finset.mem_univ i), he, add_sub_cancel_right,
    add_sub_cancel_right]

variable (K : Type*) [Field K]

abbrev wordBasis (m : ℕ) := Pi.basisFun K (Word m)
local notation "M" => toMatrix (wordBasis K m) (wordBasis K m)

theorem place_entry (σ : Equiv.Perm (Fin m)) (x y : Word m) :
    M (place K Bool σ) x y = if x ∘ σ = y then 1 else 0 := by
  rw [wordBasis, toMatrix_eq_toMatrix', toMatrix'_apply]
  exact Pi.single_apply y 1 (x ∘ σ)

theorem slot_entry (a : End K (V K)) (i : Fin m) (x y : Word m) :
    M (slot i a) x y =
      if off i x y then toMatrix (b K) (b K) a (x i) (y i) else 0 := by
  rw [wordBasis, b, toMatrix_eq_toMatrix', toMatrix_eq_toMatrix', toMatrix'_apply, toMatrix'_apply]
  change a (fun t => (Pi.single y 1 : Word m → K) (Function.update x i t)) (x i) = _
  by_cases h : off i x y
  · rw [ite_eq_left h]
    have he : (fun t => (Pi.single y 1 : Word m → K) (Function.update x i t)) =
        (Pi.single (y i) 1 : V K) := by
      funext t
      simp only [Pi.single_apply, update_off, h, true_and]
    rw [he]
  · rw [ite_eq_right h]
    have he : (fun t => (Pi.single y 1 : Word m → K) (Function.update x i t)) = 0 := by
      funext t
      simp [update_off, h]
    rw [he, map_zero]; rfl

theorem slots_H : M (slots m (H K)) = Matrix.diagonal (fun x => (weight x : K)) := by
  rw [slots, map_sum]
  ext x y
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    have hx (i : Fin m) : off i x x := fun _ _ => rfl
    simp only [slot_entry, mat_H, hx, weight, Int.cast_sum, ite_true, Matrix.diagonal_apply_eq]
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [slot_entry, mat_H, Matrix.diagonal_apply]
  split
  next he =>
    refine ite_eq_right fun hi => h ?_
    funext j
    by_cases hj : j = i
    · rw [hj, hi]
    exact he j hj
  · rfl

theorem slots_E (x y : Word m) :
    M (slots m (E K)) (rev y) (rev x) = M (slots m (E K)) x y := by
  rw [slots, map_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := congrArg (fun a => toMatrix (b K) (b K) a (x i) (y i)) (adj_E K)
  dsimp only [D] at he
  rw [adj_apply] at he
  simp only [slot_entry, off_rev]
  dsimp only [rev]
  rw [he]

variable [CharZero K]

theorem slots_allowed {a : End K (V K)} {all : Bool} (ha : a ∈ R K all) :
    slots m a ∈ table (wordBasis K m) all weight := by
  apply Subalgebra.sum_mem
  intro i _
  change Allowed all weight (M (slot i a))
  intro x y
  rw [slot_entry]
  split
  next h =>
    exact ⟨(ha _ _).1, fun h0 h1 => (ha _ _).2 h0 (by have := h.weights; omega)⟩
  exact ⟨ratZero, fun _ _ => rfl⟩

theorem place_allowed (all : Bool) (σ : Equiv.Perm (Fin m)) :
    place K Bool σ ∈ table (wordBasis K m) all weight := by
  intro x y
  rw [place_entry]
  split
  next h =>
    subst y
    exact ⟨ratOne, fun _ he => by rw [perm_weight] at he; exact (lt_irrefl _ he).elim⟩
  exact ⟨ratZero, fun _ _ => rfl⟩

end Words

section Tensor

abbrev Pair (m : ℕ) := Bool × Word m
variable {m : ℕ}
def W (i : Pair m) : ℤ := wt i.1 + weight i.2
def swap (i : Pair m) : Pair m := (!i.1, rev i.2)
theorem swap_swap : Function.Involutive (swap (m := m)) := by
  rintro ⟨i,x⟩
  simp [swap]
  funext t
  simp [rev]
theorem swap_W (i : Pair m) : W (swap i) = -W i := by
  rw [W, swap, flip_weight, W]
  cases i.1 <;> simp [wt] <;> ring
theorem W_even (i : Pair m) : parity (1*(m+1)) (W i) = 1 := by
  obtain ⟨k,hk⟩ := word_even i.2
  unfold parity W
  cases i.1 <;> simp [wt] <;> omega

theorem rev_perm (σ : Equiv.Perm (Fin m)) (x y : Word m) :
    rev y ∘ σ = rev x ↔ x ∘ (σ⁻¹ : Equiv.Perm (Fin m)) = y := by
  constructor
  · intro h
    funext i
    simpa [rev] using congrArg Bool.not (congrFun h (σ.symm i)).symm
  intro h
  funext i
  simpa [rev] using congrArg Bool.not (congrFun h (σ i)).symm

variable (K : Type*) [Field K]

abbrev B (m : ℕ) : Basis (Pair m) K (Power K Bool m) :=
  (b K).tensorProduct (wordBasis K m)
abbrev T (m : ℕ) := adj (B K m) swap
local notation "A" => toMatrix (b K) (b K)
local notation "M" => toMatrix (wordBasis K m) (wordBasis K m)
local notation "C" => toMatrix (B K m) (B K m)

theorem ten_entry (a : End K (V K)) (c : End K (Word m → K)) (i j : Pair m) :
    C (TensorProduct.map a c) i j = A a i.1 j.1 * M c i.2 j.2 := by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  rw [toMatrix_apply, toMatrix_apply, toMatrix_apply, B, Basis.tensorProduct_apply,
    TensorProduct.map_tmul, Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

theorem total_diag :
    C (total m (H K)) = Matrix.diagonal (fun x => (W x : K)) := by
  ext i j
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  rw [total, map_add, Matrix.add_apply, ten_entry, ten_entry, mat_H, slots_H, toMatrix_one,
    toMatrix_one, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j <;> by_cases hxy : x = y <;> simp [hij,hxy,W]

theorem total_adj : T K m (total m (E K)) = total m (E K) := by
  apply (toMatrix (B K m) (B K m)).injective
  ext i j
  have he := congrArg (fun a => A a i.1 j.1) (adj_E K)
  dsimp only [D] at he
  rw [adj_apply] at he
  rw [T, adj_apply, total, map_add, Matrix.add_apply, Matrix.add_apply, ten_entry, ten_entry,
    ten_entry, ten_entry, toMatrix_one, toMatrix_one]
  have hn : rev j.2 = rev i.2 ↔ i.2 = j.2 := by
    constructor
    · intro h
      funext t
      simpa [rev] using congrArg Bool.not (congrFun h t).symm
    · intro h; rw [h]
  simp only [swap, slots_E, he, Matrix.one_apply, hn, Bool.not_inj_iff]
  simp only [eq_comm (a := j.1) (b := i.1)]

theorem adj_perm (a : End K (V K)) (σ : Equiv.Perm (Fin m)) :
    T K m (TensorProduct.map a (place K Bool σ)) =
      TensorProduct.map (D K a) (place K Bool σ⁻¹) := by
  apply (toMatrix (B K m) (B K m)).injective
  ext i j
  rw [T, adj_apply, ten_entry, ten_entry, D, adj_apply, place_entry, place_entry]
  simp only [swap, rev_perm]

variable [CharZero K]

abbrev N (m : ℕ) (all : Bool) := table (B K m) all W

theorem tensor_mem {a : End K (V K)} {c : End K (Word m → K)} {all : Bool}
    (ha : a ∈ R K all) (hc : c ∈ table (wordBasis K m) all weight) :
    TensorProduct.map a c ∈ N K m all := by
  intro i j
  rw [ten_entry]
  refine ⟨ratMul (ha _ _).1 (hc _ _).1, ?_⟩
  intro h hlt
  unfold W at hlt
  by_cases hh : wt i.1 < wt j.1
  · rw [(ha _ _).2 h hh, zero_mul]
  rw [(hc i.2 j.2).2 h (by omega), mul_zero]

theorem diagonal_mem {a : End K (V K)} {all : Bool} (ha : a ∈ R K all) :
    total m a ∈ N K m all :=
  (N K m all).add_mem (tensor_mem K ha (Subalgebra.one_mem _))
    (tensor_mem K (Subalgebra.one_mem _) (slots_allowed K ha))

theorem system (m : ℕ) (all : Bool) :
    Correspondences (1*(m+1)) (N K m all) (total m (H K)) (total m (E K)) 1 (T K m) :=
  make_system (B K m) swap_swap swap_W W_even (total_diag K) (diagonal_mem K (mem_E K all))
    (total_adj K)

end Tensor

section Contraction

variable (K : Type*) [Field K] [CharZero K] {m : ℕ} {all : Bool}

local notation "A" => toMatrix (b K) (b K)
local notation "C" => toMatrix (B K m) (B K m)

theorem contraction (z : End K (Power K Bool m)) (hz : z ∈ N K m all) :
    ∃ u ∈ R K all, ∀ a : End K (V K),
      trace K _ (TensorProduct.map a 1 * z) = trace K _ (a * u) := by
  let L : Matrix Bool Bool K := Matrix.of fun i j => ∑ x : Word m, C z (i,x) (j,x)
  let u := (A).symm L
  have hu : A u = L := LinearEquiv.apply_symm_apply _ _
  refine ⟨u, ?_, ?_⟩
  · change Allowed all wt (A u)
    rw [hu]
    intro i j
    refine ⟨ratSum (fun x => (hz (i,x) (j,x)).1), ?_⟩
    intro h ht
    exact Finset.sum_eq_zero fun x _ => (hz (i,x) (j,x)).2 h (by simp [W, ht])
  intro a
  rw [trace_eq_matrix_trace K (B K m), trace_eq_matrix_trace K (b K), toMatrix_mul,
    toMatrix_mul, hu, Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, ten_entry, toMatrix_one,
    Matrix.one_apply, L, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

theorem compatible (all : Bool) (m : ℕ) :
    Compatible 1 (R K all) (H K) (E K) 1 (D K) m (N K m all) 1 (T K m) := by
  refine ⟨system K m all, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ ha => tensor_mem K ha (Subalgebra.one_mem _)
  · exact fun _ ha => diagonal_mem K ha
  · exact fun σ => tensor_mem K (Subalgebra.one_mem _) (place_allowed K all σ)
  · exact fun a _ σ => adj_perm K a σ
  · intro x hx
    simpa only [one_mul] using contraction K x hx

/-- Both branches of the theorem have models, with every power realized
simultaneously. No realization by a variety is claimed. -/
public theorem realized (all : Bool) :
    ∃ (S : Subalgebra ℚ (End K (Bool → K))) (h e f ε : End K (Bool → K))
      (d : End K (End K (Bool → K))),
      Correspondences 1 S h e ε d ∧ h*e - e*h = (2 : K) • e ∧
      h*f - f*h = (-2 : K) • f ∧ e*f - f*e = h ∧ (f ∈ S ↔ all = true) ∧
      ∀ m, ∃ S' ε' d', Compatible 1 S h e ε d m S' ε' d' :=
  ⟨R K all, H K, E K, F K, 1, D K, base K all, (sl K).1, (sl K).2.1, (sl K).2.2, mem_F K all,
    fun m => ⟨N K m all, 1, T K m, compatible K all m⟩⟩

end Contraction

end TruthMines.Results.LefschetzPrimitiveLifting.Model
end
