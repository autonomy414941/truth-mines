/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Abel

/-! # Integral moment recovery for a hyperplane filtration

An additive proof used to identify the Chow coordinates, without assuming
that localization at a closed hyperplane is injective. -/

@[expose] public section
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace.Flag
universe u v
variable {A : Type u} [AddCommGroup A] {P : ℕ → Type v} [∀ n, AddCommGroup (P n)]
  (F : ∀ n, A →+ P n) (I : ∀ n, P n →+ P (n+1)) (C : ∀ n, P n →+ P n) (D : ∀ n, P n →+ A)

private def moment (n : ℕ) : ℕ → P n →+ A
  | 0 => D n
  | j+1 => (moment n j).comp (C n)

private theorem moment_closed
    (hD : ∀ n x, D (n+1) (I n x) = D n x)
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x)) (n j : ℕ) (x : P n) :
    moment C D (n+1) j (I n x) = moment C D n j x := by
  induction j generalizing x with
  | zero => exact hD n x
  | succ j ih => simpa only [moment,AddMonoidHom.comp_apply,hC] using ih (C n x)

private theorem moment_flat
    (h₀ : ∀ a, D 0 (F 0 a) = a) (hD' : ∀ n a, D (n+1) (F (n+1) a) = 0)
    (hCF : ∀ n a, C (n+1) (F (n+1) a) = I n (F n a))
    (hD : ∀ n x, D (n+1) (I n x) = D n x)
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x)) (n j : ℕ) (hj : j ≤ n) (a : A) :
    moment C D n j (F n a) = if j = n then a else 0 := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j; simpa only [eq_self,ite_true,moment] using h₀ a
  | succ n ih =>
    cases j with
    | zero => simpa only [moment,Nat.zero_ne_add_one,ite_false] using hD' n a
    | succ j =>
      change moment C D (n+1) j (C (n+1) (F (n+1) a)) = _
      rw [hCF,moment_closed I C D hD hC,ih _ (Nat.le_of_succ_le_succ hj)]
      simp


/-- Integration of the jth hyperplane power against the full cylinder.
Only the top power has nonzero pushforward, with positive sign. -/
theorem push_iterate_flat
    (h₀ : ∀ a, D 0 (F 0 a) = a) (hD' : ∀ n a, D (n+1) (F (n+1) a) = 0)
    (hCF : ∀ n a, C (n+1) (F (n+1) a) = I n (F n a))
    (hD : ∀ n x, D (n+1) (I n x) = D n x)
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x)) (n j : ℕ) (hj : j ≤ n) (a : A) :
    D n ((C n)^[j] (F n a)) = if j = n then a else 0 := by
  have H (b : P n) (d : ℕ) : D n ((C n)^[d] b) = moment C D n d b := by
    induction d generalizing b with
    | zero => rfl
    | succ d ih => exact ih (C n b)
  exact (H (F n a) j).trans (moment_flat F I C D h₀ hD' hCF hD hC n j hj a)

/-- Columns are arranged in ascending fibre dimension; the last is the
flat pullback, and all preceding columns lie in the actual hyperplane. -/
def expansion : (n : ℕ) → (Fin (n+1) → A) → P n
  | 0, a => F 0 (a 0)
  | n+1, a => I n (expansion n (fun j ↦ a j.castSucc)) + F (n+1) (a (Fin.last (n+1)))

private theorem detected
    (h₀ : ∀ a, D 0 (F 0 a) = a) (hD' : ∀ n a, D (n+1) (F (n+1) a) = 0)
    (hCF : ∀ n a, C (n+1) (F (n+1) a) = I n (F n a))
    (hD : ∀ n x, D (n+1) (I n x) = D n x)
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x))
    (hgen₀ : Function.Surjective (F 0))
    (hgen : ∀ n z, ∃ b a, z = I n b + F (n+1) a)
    (n : ℕ) (x : P n) (hx : ∀ j ≤ n, moment C D n j x = 0) : x = 0 := by
  induction n with
  | zero =>
    obtain ⟨a,rfl⟩ := hgen₀ x
    have h : a = 0 := (h₀ a).symm.trans (hx 0 (Nat.zero_le 0))
    simp [h]
  | succ n ih =>
    obtain ⟨b,a,rfl⟩ := hgen n x
    have H := moment_flat F I C D h₀ hD' hCF hD hC
    have hb : b = 0 := ih b (by
      intro j hj
      have eq := hx j (Nat.le_succ_of_le hj)
      simpa only [map_add,moment_closed I C D hD hC,H _ _ (Nat.le_succ_of_le hj),
        Nat.ne_of_lt (Nat.lt_succ_of_le hj),ite_false,add_zero] using eq)
    subst b
    have eq := hx (n+1) (le_refl _)
    have ha : a = 0 := by simpa only [map_zero,zero_add,H _ _ (le_refl _),eq_self,ite_true] using eq
    simp [ha]

/-- The complete flag expansion is an isomorphism, from self-intersection
and the proper moments, not from an assumed left half of localization. -/
theorem expansion_bijective
    (h₀ : ∀ a, D 0 (F 0 a) = a) (hD' : ∀ n a, D (n+1) (F (n+1) a) = 0)
    (hCF : ∀ n a, C (n+1) (F (n+1) a) = I n (F n a))
    (hD : ∀ n x, D (n+1) (I n x) = D n x)
    (hC : ∀ n x, C (n+1) (I n x) = I n (C n x))
    (hgen₀ : Function.Surjective (F 0))
    (hgen : ∀ n z, ∃ b a, z = I n b + F (n+1) a)
    (n : ℕ) : Function.Bijective (expansion F I n) := by
  induction n with
  | zero =>
    constructor
    · intro a b hab
      have e : a 0 = b 0 := (h₀ (a 0)).symm.trans ((congrArg (D 0) hab).trans (h₀ (b 0)))
      funext j; have hj : j = 0 := Fin.ext (by omega); simpa only [hj] using e
    · intro z; obtain ⟨a,ha⟩ := hgen₀ z
      exact ⟨fun _ ↦ a,ha⟩
  | succ n ih =>
    constructor
    · intro a b hab
      let u := expansion F I n (fun j ↦ a j.castSucc) - expansion F I n (fun j ↦ b j.castSucc)
      let v := a (Fin.last (n+1)) - b (Fin.last (n+1))
      have e : I n u + F (n+1) v = 0 := by
        change I n _ + F (n+1) _ = I n _ + F (n+1) _ at hab
        dsimp only [u,v]; rw [map_sub,map_sub]; rw [← sub_eq_zero] at hab; abel_nf at hab ⊢; exact hab
      have H := moment_flat F I C D h₀ hD' hCF hD hC
      have hu := detected F I C D h₀ hD' hCF hD hC hgen₀ hgen n u (by
        intro j hj
        have e' := congrArg (moment C D (n+1) j) e
        simpa only [map_add,map_zero,moment_closed I C D hD hC,H _ _ (Nat.le_succ_of_le hj),
          Nat.ne_of_lt (Nat.lt_succ_of_le hj),ite_false,add_zero] using e')
      have ev := congrArg (moment C D (n+1) (n+1)) e
      have hv : v = 0 := by simpa only [hu,map_zero,zero_add,H _ _ (le_refl _),eq_self,ite_true] using ev
      have hinit := ih.1 (sub_eq_zero.mp hu)
      funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact sub_eq_zero.mp hv
      · exact congrFun hinit i
    · intro z; obtain ⟨u,v,e⟩ := hgen n z; obtain ⟨a,ha⟩ := ih.2 u
      refine ⟨Fin.snoc a v,?_⟩
      simpa only [expansion,Fin.snoc_castSucc,Fin.snoc_last,ha] using e.symm

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace.Flag
