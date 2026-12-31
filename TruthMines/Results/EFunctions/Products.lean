module

public import TruthMines.Results.EFunctions.Transport
import TruthMines.Core.Analysis.PolynomialGrowth

/-!
# Products in the dual fundamental matrix

All ranks are over the polynomial ring. In particular, relations
among the entries of the fundamental matrix require no hypotheses.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Module Finset

instance : IsTorsionFree Poly Series :=
  IsTorsionFree.of_smul_eq_zero fun p y hy => by
    change (p : Series) * y = 0 at hy
    simpa only [mul_eq_zero, Polynomial.coe_eq_zero_iff] using hy

lemma shift_mul_mem {W : Submodule Poly Series} {x : Series} (hx : x ∈ W) (p : Poly) :
    shift p * x ∈ W := W.smul_mem (Polynomial.taylor 1 p) hx

namespace Transport

variable {α : Type} [Fintype α] {g : Poly} {A : Matrix α α Poly} (H : Transport g A)

def entry (a : α × α) : Series := H.mat a.1 a.2

def products (D : ℕ) : Set Series :=
  {y | ∃ l : List (α × α), l.length ≤ D ∧ (l.map H.entry).prod = y}

def space (D : ℕ) := Submodule.span Poly (H.products D)

open scoped Classical in
private def monomials (D : ℕ) (u : α × α → Fin (D+1)) : Series :=
  ∏ a, H.entry a ^ (u a).val

private lemma products_subset (D : ℕ) : H.products D ⊆ Set.range (H.monomials D) := by
  classical
  rintro _ ⟨l,hl,rfl⟩
  refine ⟨fun a => ⟨l.count a, Nat.lt_succ_of_le (List.count_le_length.trans hl)⟩, ?_⟩
  rw [prod_list_map_count]
  exact (prod_subset (subset_univ l.toFinset) fun i _ hi => by
    simp [List.count_eq_zero.mpr (by simpa using hi : i ∉ l)]).symm

instance finite (D : ℕ) : Module.Finite Poly (H.space D) :=
  Module.Finite.span_of_finite Poly ((Set.finite_range _).subset (H.products_subset D))

instance free (D : ℕ) : Module.Free Poly (H.space D) := Module.free_of_finite_type_torsion_free'

lemma rank_bound (D : ℕ) : finrank Poly (H.space D) ≤ (D+1)^Fintype.card (α × α) := by
  classical
  let := Module.Finite.span_of_finite Poly (Set.finite_range (H.monomials D))
  refine (Submodule.finrank_mono (Submodule.span_mono (R := Poly)
    (H.products_subset D))).trans ((finrank_span_le_card _).trans ?_)
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans (by simp)

lemma rank_pos (D : ℕ) : 0 < finrank Poly (H.space D) := by
  rw [finrank_pos_iff]
  have ho : (1 : Series) ∈ H.space D := Submodule.subset_span ⟨[], Nat.zero_le D, rfl⟩
  exact ⟨⟨⟨1,ho⟩,0,fun h => one_ne_zero (congrArg Subtype.val h : (1 : Series) = 0)⟩⟩

theorem step {u v : ℕ} (h : u < v) :
    ∃ D : ℕ, u * finrank Poly (H.space (D+1)) < v * finrank Poly (H.space D) := by
  let a := fun n => finrank Poly (H.space n)
  have huv : (u : ℝ) < v := by exact_mod_cast h
  obtain ⟨D,hD⟩ := TruthMines.Core.Analysis.exists_slow_step
    (g := fun n => (a n : ℝ)) (fun n => by exact_mod_cast H.rank_pos n)
    (d := Fintype.card (α × α)) (fun n => by exact_mod_cast H.rank_bound n)
    (C := (v : ℝ)) (δ := (v : ℝ) - u) (by positivity) (sub_pos.mpr huv) 1
  have he : (u : ℝ) * a (D+1) < (v : ℝ) * a D := by nlinarith only [hD]
  exact ⟨D, by exact_mod_cast he⟩

lemma mul_mem {D : ℕ} {x : Series} (hx : x ∈ H.space D) (i j : α) :
    H.mat i j * x ∈ H.space (D+1) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,hl,rfl⟩ := h
    exact Submodule.subset_span ⟨(i,j) :: l, Nat.succ_le_succ hl, rfl⟩
  | zero => simp
  | add x y _ _ ih ih' => rw [mul_add]; exact (H.space _).add_mem ih ih'
  | smul p x _ ih => rw [mul_smul_comm]; exact (H.space _).smul_mem _ ih

private lemma diff_prod (l : List (α × α)) {D : ℕ} (h : l.length ≤ D) :
    localDiff g (l.map H.entry).prod ∈ H.space D := by
  induction l generalizing D with
  | nil => simp
  | cons a l ih =>
    cases D with
    | zero => simp at h
    | succ D =>
      have hl := Nat.le_of_succ_le_succ h
      rw [List.map_cons, List.prod_cons, localDiff_mul, entry, H.diff, neg_mul, sum_mul]
      refine (H.space _).add_mem ((H.space _).neg_mem ((H.space _).sum_mem fun k _ => ?_))
        (H.mul_mem (ih hl) _ _)
      rw [mul_assoc]
      exact shift_mul_mem (H.mul_mem (Submodule.subset_span ⟨l,hl,rfl⟩) _ _) _

lemma diff_mem {D : ℕ} {x : Series} (hx : x ∈ H.space D) : localDiff g x ∈ H.space D := by
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨l,hl,rfl⟩ := h; exact H.diff_prod l hl
  | zero => simp
  | add x y _ _ ih ih' => rw [map_add]; exact (H.space _).add_mem ih ih'
  | smul p x hx ih =>
    change localDiff g ((p : Series) * x) ∈ _
    rw [localDiff_mul, localDiff_apply, PowerSeries.derivative_coe, mul_assoc]
    exact (H.space _).add_mem (shift_mul_mem ((H.space _).smul_mem _ hx) g)
      ((H.space _).smul_mem p ih)

end Transport
end TruthMines.EFunctions
