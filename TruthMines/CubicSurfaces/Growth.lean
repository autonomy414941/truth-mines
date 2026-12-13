import TruthMines.CubicSurfaces.Cone

/-! # Heights of forms and the derivatives of a plane lift -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

lemma form_growth (K : ℕ) (F : Form) :
    ∃ c : ℕ, ∀ {X : ℕ}, 2 ≤ X → ∀ {x : Point}, Small (X^K) x →
      (eval x F).natAbs ≤ X^c := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs,fun {X} hX {x} _ => ?_⟩
    rw [eval_C]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hX _)
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b+1,fun {X} hX {x} hx => ?_⟩
    rw [map_add,pow_succ]
    refine (Int.natAbs_add_le _ _).trans ?_
    have h : 0 < X := by omega
    calc
      _ ≤ X^(max a b) + X^(max a b) := Nat.add_le_add
        ((ha hX hx).trans (Nat.pow_le_pow_right h (le_max_left a b)))
        ((hb hX hx).trans (Nat.pow_le_pow_right h (le_max_right a b)))
      _ = _ := by rw [← mul_two]
      _ ≤ _ := Nat.mul_le_mul_left _ hX
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a + K,fun {X} hX {x} hx => ?_⟩
    rw [map_mul,eval_X,Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (ha hX hx) (hx i)

def cost (K : ℕ) (F : Form) := (form_growth K F).choose

lemma eval_bound {K X : ℕ} (hX : 2 ≤ X) {x : Point} (hx : Small (X^K) x) (F : Form) :
    (eval x F).natAbs ≤ X ^ cost K F :=
  (form_growth K F).choose_spec hX hx

def coneCost (K d : ℕ) := univ.sup fun a : Grid d × Fin (d+1) × Fin 2 =>
  cost K (pderiv (ax a.2.2) (coneTerm a.2.1.val (powerIndex a.1)))

lemma coneCost_le (K d : ℕ) (a : Grid d) (n : Fin (d+1)) (i : Fin 2) :
    cost K (pderiv (ax i) (coneTerm n.val (powerIndex a))) ≤ coneCost K d := by
  let f (z : Grid d × Fin (d+1) × Fin 2) :=
    cost K (pderiv (ax z.2.2) (coneTerm z.2.1.val (powerIndex z.1)))
  change f (a,n,i) ≤ univ.sup f
  exact Finset.le_sup (f := f) (mem_univ (a,n,i))

lemma cone_bound {K X d h : ℕ} (hX : 2 ≤ X) {x : Point} (hx : Small (X^K) x)
    {p : Curve} (hd : p.totalDegree ≤ d) (hs : #p.support ≤ X)
    {v : Power → ℤ} (hv : ∀ m ∈ p.support, (v m).natAbs ≤ X^h)
    (i : Fin 2) :
    (part (cone p.totalDegree p.support v) (ax i) x).natAbs ≤ X^(1+h+coneCost K d) := by
  simp only [part,cone,map_sum,pderiv_C_mul,map_mul,eval_C]
  refine (Int.natAbs_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ ∈ p.support, X^h * X^coneCost K d)
  · refine sum_le_sum fun m hm => ?_
    rw [Int.natAbs_mul]
    refine Nat.mul_le_mul (hv m hm) ((eval_bound hX hx _).trans ?_)
    obtain ⟨a,rfl⟩ := grid_covers hd hm
    apply Nat.pow_le_pow_right (by omega)
    exact coneCost_le K d a ⟨p.totalDegree,Nat.lt_succ_of_le hd⟩ i
  rw [sum_const,smul_eq_mul,pow_add,pow_add,pow_one,mul_assoc]
  exact Nat.mul_le_mul_right _ hs

end CubicSurfaces
