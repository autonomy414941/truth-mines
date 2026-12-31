module

public import TruthMines.Results.EFunctions.Vanish

/-! # A fixed rational exceptional space for weighted boxes -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset Filter
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers clear_den)

variable {I L ι : Type} [Fintype I] [Fintype L] [Fintype ι] {g : Poly} {A : Matrix I I Poly}
    {f : L → Test I} {w : L → ℕ} {B : ℕ} {v : ι → I → ℚ} {M : ℝ}

def Detects (D : Connection g (I → Poly)) (v : ι → I → ℚ) : Prop :=
  ∀ p : I → Poly, p ≠ 0 → ∃ k : ℕ, ∃ i, atOne (D.op^[k] p) ⬝ᵥ v i ≠ 0

def Accounts (f : L → Test I) (v : ι → I → ℚ) (x : ι → ℤ) (z : L → ℂ) : Prop :=
  ∀ p : I → Poly, (↑(∑ i, (x i : ℚ) * (atOne p ⬝ᵥ v i)) : ℂ) = ∑ l, z l * value (f l p)

def Exceptional (f : L → Test I) (w : L → ℕ) (v : ι → I → ℚ) (B : ℕ) (M : ℝ) : Prop :=
  ∃ R : ℕ, 0 < R ∧ ∃ W : Submodule ℚ (ι → ℚ), W ≠ ⊤ ∧
    ∀ᶠ t : ℕ in atTop, ∀ (x : ι → ℤ) (z : L → ℂ),
      Accounts f v x z → (∀ l, (t : ℝ)^(R*t*B) * ‖z l‖ ≤ M * (t : ℝ)^(R*t*w l)) →
      (fun i => (x i : ℚ)) ∈ W

omit [Fintype L] [Fintype ι] in
lemma atOne_combine {J : Type} [Fintype J] (b : J → I → Poly) (q : J → Poly) (y : I → ℚ) :
    atOne (combine b q) ⬝ᵥ y = ∑ j, atOne q j * (atOne (b j) ⬝ᵥ y) := by
  simp only [atOne, combine_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

omit [Fintype L] [Fintype ι] in
private lemma observes {d : ℕ} {b : Fin d → I → Poly} {C : Matrix (Fin d) (Fin d) Poly}
    (hv : Detects (Connection.coordinates g A) v) (hd : 0 < d)
    (hb : LinearIndependent Poly b) (hs : Stable (Connection.coordinates g A) b C) :
    ∃ j i, atOne (b j) ⬝ᵥ v i ≠ 0 := by
  let j : Fin d := ⟨0,hd⟩
  have he (k : ℕ) : ∃ q, (Connection.coordinates g A).op^[k] (b j) = combine b q := by
    induction k with
    | zero =>
      refine ⟨unitFrame j,?_⟩
      simp [combine_apply,unitFrame,Pi.single_apply,ite_smul]
    | succ k ih =>
      obtain ⟨q,hq⟩ := ih
      rw [Function.iterate_succ_apply',hq,hs.combine_op]
      exact ⟨_,rfl⟩
  obtain ⟨k,i,hk⟩ := hv _ (hb.ne_zero j)
  obtain ⟨q,hq⟩ := he k
  by_contra! h
  exact hk (by rw [hq,atOne_combine]; simp [h])

lemma Accounts.restrict {J : Type} [Fintype J] {x : ι → ℤ} {z : L → ℂ}
    (h : Accounts f v x z) (b : J → I → Poly) (a : ℚ) :
    Represents (restrictTests f b) (fun l => (a : ℂ) * z l)
      (fun j => a * (∑ i, (x i : ℚ) * (atOne (b j) ⬝ᵥ v i))) := by
  intro p
  have he : (atOne p ⬝ᵥ fun j => a * (∑ i, (x i : ℚ) * (atOne (b j) ⬝ᵥ v i))) =
      a * (∑ i, (x i : ℚ) * (atOne (combine b p) ⬝ᵥ v i)) := by
    conv => lhs; rw [dotProduct]; simp only [mul_sum]
    conv => rhs; simp only [atOne_combine, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he, Rat.cast_mul, h, mul_sum]
  simp only [restrictTests, LinearMap.comp_apply, mul_assoc]

private theorem weighted_spanning (hg : g.eval 1 ≠ 0)
    (hv : Detects (Connection.coordinates g A) v)
    (hc : Compatible (Connection.coordinates g A) f w) (hf : ∀ l p, Arithmetic (f l p))
    (hcoord : ∀ i, ∃ l, f l = coord i) (hl : ∑ l, w l < B * Fintype.card I) (hM : 0 ≤ M) :
    Exceptional f w v B M := by
  classical
  obtain ⟨d,b,C,u,hd,hb,hs,hm⟩ := minimal_exists (Connection.coordinates g A) hcoord hl
  obtain ⟨j,i,hi⟩ := observes hv hd hb hs
  obtain ⟨a,ha,ha'⟩ := clear_den fun q : ι × Fin d => atOne (b q.2) ⬝ᵥ v q.1
  obtain ⟨R,hR,h⟩ := hm.vanish hg (hc.restrict hs) (fun l p => hf l _)
    (mul_nonneg (norm_nonneg (a : ℂ)) hM)
  let r : (ι → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ s, x s * (atOne (b j) ⬝ᵥ v s)
      map_add' := by intros; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; simp [mul_sum,mul_assoc] }
  refine ⟨R,hR,LinearMap.ker r,?_,?_⟩
  · intro hz
    have hh := DFunLike.congr_fun (LinearMap.ker_eq_top.mp hz) (Pi.single i (1 : ℚ))
    exact hi (by simpa [r,Pi.single_apply,ite_mul] using hh)
  filter_upwards [h] with t ht
  intro x z hx hz
  have he := ht _ _ (by
    intro k
    rw [mul_sum]
    exact integers.sum_mem fun s _ => by
      rw [mul_left_comm]
      exact integers.mul_mem (intCast_mem _ _) (ha' (s,k)))
    (hx.restrict b a) (fun l => by
      rw [norm_mul, Rat.cast_natCast, mul_left_comm, mul_assoc ‖(a : ℂ)‖]
      exact mul_le_mul_of_nonneg_left (hz l) (norm_nonneg _))
  exact (mul_eq_zero.mp (congrFun he j)).resolve_left (by exact_mod_cast ha.ne')

def augment (f : L → Test I) : L ⊕ I → Test I := Sum.elim f coord

def augmentedWeights (I : Type) (w : L → ℕ) : L ⊕ I → ℕ := Sum.elim w fun _ => 0

omit [Fintype L] [Fintype ι] in
lemma Compatible.augment (h : Compatible (Connection.coordinates g A) f w) :
    Compatible (Connection.coordinates g A) (augment f) (augmentedWeights I w) := by
  rintro p (l|i) n hp he
  · exact h p l n hp fun j hj => he (.inl j) hj
  · change PowerSeries.X ^ (n+1) ∣ (p i : Series) at hp
    change PowerSeries.X ^ n ∣ (↑((Connection.coordinates g A).op p i) : Series)
    rw [coordinates_op, Polynomial.coe_add, Polynomial.coe_mul, ← PowerSeries.derivative_coe, poly_sum]
    refine dvd_add (dvd_mul_of_dvd_right (dvd_deriv hp) _) (dvd_sum fun j _ => ?_)
    rw [Polynomial.coe_mul]
    exact dvd_mul_of_dvd_right (he (.inr j) le_rfl) _

/-- Arbitrary tests are allowed. Coordinate tests of weight zero supply
a spanning family without changing any of the inequalities. -/
theorem weighted_boxes (hg : g.eval 1 ≠ 0)
    (hv : Detects (Connection.coordinates g A) v)
    (hc : Compatible (Connection.coordinates g A) f w) (hf : ∀ l p, Arithmetic (f l p))
    (hl : ∑ l, w l < B * Fintype.card I) (hM : 0 ≤ M) :
    Exceptional f w v B M := by
  have hf' : ∀ l p, Arithmetic (augment f l p) := by
    rintro (l|i) p
    · exact hf l p
    · exact arithmetic_poly _
  have hl' : ∑ l, augmentedWeights I w l < B * Fintype.card I := by
    simpa [augmentedWeights,Fintype.sum_sum_type]
  obtain ⟨R,hR,W,hW,h⟩ := weighted_spanning hg hv hc.augment hf'
    (fun i => ⟨.inr i,rfl⟩) hl' hM
  refine ⟨R,hR,W,hW,?_⟩
  filter_upwards [h] with t ht
  intro x z hx hz
  apply ht x (Sum.elim z fun _ => 0)
  · intro p
    simpa [augment,Fintype.sum_sum_type] using hx p
  rintro (l|i)
  · exact hz l
  · simp [augmentedWeights,hM]

end TruthMines.EFunctions
