module

public import TruthMines.Results.BinarySidon.Projection

/-!
# Invariant matrices on the Boolean cube and the elementary orbit count
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {n : ℕ}

abbrev Reorder (n : ℕ) := Equiv.Perm (Fin n)

def shuffle (σ : Reorder n) : Equiv.Perm (Word n) :=
  σ.symm.arrowCongr (Equiv.refl Bool)

@[simp] theorem shuffle_apply (σ : Reorder n) (x : Word n) (i : Fin n) :
    shuffle σ x i = x (σ i) := rfl

def Fixed (A : Cube n) : Prop :=
  ∀ σ : Reorder n, A.submatrix (shuffle σ) (shuffle σ) = A

variable {A B : Cube n}

theorem Fixed.eq (h : Fixed A) (σ : Reorder n) (x y : Word n) :
    A (shuffle σ x) (shuffle σ y) = A x y :=
  congrFun (congrFun (h σ) x) y

theorem fixed_of (h : ∀ (σ : Reorder n) x y, A (shuffle σ x) (shuffle σ y) = A x y) :
    Fixed A := fun σ ↦ Matrix.ext (h σ)

theorem Fixed.mul (ha : Fixed A) (hb : Fixed B) : Fixed (A * B) := by
  intro σ
  rw [← submatrix_mul_equiv _ _ _ (shuffle σ), ha σ, hb σ]

theorem Fixed.trans (ha : Fixed A) : Fixed Aᵀ := by
  intro σ
  rw [← transpose_submatrix, ha σ]

theorem Fixed.add (ha : Fixed A) (hb : Fixed B) : Fixed (A + B) := by
  exact fixed_of fun σ x y ↦ by simp only [Matrix.add_apply, ha.eq, hb.eq]

theorem Fixed.smul (ha : Fixed A) (t : ℝ) : Fixed (t • A) :=
  fixed_of fun σ x y ↦ by simp only [Matrix.smul_apply, ha.eq]

theorem fixed_sum {κ : Type} [Fintype κ] {f : κ → Cube n} (hf : ∀ k, Fixed (f k)) :
    Fixed (∑ k, f k) := by
  apply fixed_of
  intro σ x y
  simp only [Matrix.sum_apply]
  exact sum_congr rfl fun k _ ↦ (hf k).eq σ x y

theorem fixed_diagonal {d : Word n → ℝ} (hd : ∀ (σ : Reorder n) x, d (shuffle σ x) = d x) :
    Fixed (diagonal d) := by
  apply fixed_of
  intro σ x y
  simp [diagonal_apply, hd]

def hist {α : Type} [DecidableEq α] (f : Fin n → α) (a : α) : Fin (n+1) :=
  ⟨(univ.filter fun i ↦ f i = a).card, Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

theorem hist_reindex {α : Type} [DecidableEq α] (f : Fin n → α) (σ : Reorder n) :
    hist (fun i ↦ f (σ i)) = hist f := by
  funext a
  apply Fin.ext
  have h := Equiv.sum_comp σ (fun i ↦ if f i = a then 1 else (0 : ℕ))
  simpa only [hist, sum_boole, Nat.cast_id] using h

theorem hist_eq {α : Type} [DecidableEq α] {f g : Fin n → α} (h : hist f = hist g) :
    ∃ σ : Reorder n, ∀ i, g (σ i) = f i := by
  have hc (a : α) : Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrArg Fin.val (congrFun h a)
  let e (a : α) := Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem Fixed.level (ha : Fixed A) {x y : Word n} (h : hist x = hist y) : A x x = A y y := by
  obtain ⟨σ, hs⟩ := hist_eq h
  have e : shuffle σ y = x := funext hs
  simpa only [e] using ha.eq σ y y

abbrev Class (n : ℕ) := Bool × Bool → Fin (n+1)

def joint (x y : Word n) : Class n := hist (fun i ↦ (x i, y i))

theorem Fixed.joint_eq (ha : Fixed A) {x y u v : Word n} (h : joint x y = joint u v) :
    A x y = A u v := by
  obtain ⟨σ, hs⟩ := hist_eq h
  have e : shuffle σ u = x := funext fun i ↦ congrArg Prod.fst (hs i)
  have f : shuffle σ v = y := funext fun i ↦ congrArg Prod.snd (hs i)
  simpa only [e, f] using ha.eq σ u v

def block (t : Class n) : Cube n := Matrix.of fun x y ↦ if joint x y = t then 1 else 0

theorem fixed_block (t : Class n) : Fixed (block t) := by
  apply fixed_of
  intro σ x y
  have h : joint (shuffle σ x) (shuffle σ y) = joint x y :=
    hist_reindex (fun i ↦ (x i, y i)) σ
  simp only [block, of_apply, h]

theorem Fixed.expand (ha : Fixed A) : ∃ c : Class n → ℝ, A = ∑ t, c t • block t := by
  have h (t : Class n) : ∃ z : ℝ, ∀ x y, joint x y = t → A x y = z := by
    by_cases ht : ∃ x y, joint x y = t
    · obtain ⟨x, y, he⟩ := ht
      exact ⟨A x y, fun _ _ h' ↦ ha.joint_eq (h'.trans he.symm)⟩
    · exact ⟨0, fun u v h' ↦ False.elim (ht ⟨u,v,h'⟩)⟩
  choose c hc using h
  refine ⟨c, ?_⟩
  ext x y
  simp [Matrix.sum_apply, block, hc (joint x y) x y rfl]

end TruthMines.Results.BinarySidon
