module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.CoherentRectangleTransfer

/-! Matrix entries of products of operators on disjoint actual wire
registers, allowing unequal register sizes. This is the exact tensor
factorization used for physical child subcircuits, without restrictions
on ambient state entanglement. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def WireFamilyDisjoint {α : Type*} {n : ℕ} {d : α → ℕ} (e : ∀ a, Fin (d a) ↪ Fin n) : Prop :=
  ∀ a b, a≠b → WireDisjoint (e a) (e b)

def wireFamilyProduct {α : Type*} {n : ℕ} {d : α → ℕ} (e : ∀ a, Fin (d a) ↪ Fin n)
    (A : ∀ a, Matrix (ABNOut (d a)) (ABNOut (d a)) ℂ) (as : List α) :
    Matrix (ABNOut n) (ABNOut n) ℂ :=
  (as.map fun a => wireLift (e a) (A a)).prod

def FamilySpectators {α : Type*} {n : ℕ} {d : α → ℕ} (e : ∀ a, Fin (d a) ↪ Fin n)
    (as : List α) (x y : ABNOut n) : Prop :=
  ∀ j, (∀ a∈as, ¬∃ i, e a i=j) → x j=y j

theorem wireLift_mul_col {n k : ℕ} (e : Fin k ↪ Fin n) (A : Matrix (ABNOut k) (ABNOut k) ℂ)
    (B : Matrix (ABNOut n) (ABNOut n) ℂ) (x y : ABNOut n) :
    (wireLift e A*B) x y=∑ z : ABNOut k, A (wireSlice e x) z * B (wirePatch e x z) y :=
  wireLift_mulVec e A (fun j => B j y) x

/-- Every component acts on its own actual wire slice. The only
remaining factor is equality on all spectators outside the family. -/
theorem wireFamilyProduct_apply {α : Type*} {n : ℕ} {d : α → ℕ} (e : ∀ a, Fin (d a) ↪ Fin n)
    (A : ∀ a, Matrix (ABNOut (d a)) (ABNOut (d a)) ℂ)
    (hd : WireFamilyDisjoint e) (as : List α) (hn : as.Nodup) (x y : ABNOut n) :
    wireFamilyProduct e A as x y =
      @ite ℂ (FamilySpectators e as x y) (Classical.propDecidable _)
        (as.map fun a => A a (wireSlice (e a) x) (wireSlice (e a) y)).prod 0 := by
  classical
  induction as generalizing x y with
  | nil =>
    change (1 : Matrix (ABNOut n) (ABNOut n) ℂ) x y = if _ then 1 else 0
    by_cases h : x=y
    · subst y
      have hs : FamilySpectators e [] x x := fun _ _ => rfl
      rw [ite_eq_left hs,Matrix.one_apply_eq]
    · have hn : ¬FamilySpectators e [] x y := fun he => h (funext fun j => he j (by simp))
      rw [ite_eq_right hn,Matrix.one_apply_ne h]
  | cons a as ih =>
    have ha := (List.nodup_cons.1 hn).1
    have hn' := (List.nodup_cons.1 hn).2
    change (wireLift (e a) (A a)*wireFamilyProduct e A as) x y = _
    rw [wireLift_mul_col,Finset.sum_eq_single (wireSlice (e a) y)]
    · rw [ih hn']
      have he :
          FamilySpectators e as (wirePatch (e a) x (wireSlice (e a) y)) y ↔
            FamilySpectators e (a::as) x y := by
        constructor
        · intro h j hj
          have hna := hj a List.mem_cons_self
          have hn' := fun b hb => hj b (List.mem_cons_of_mem a hb)
          have hh := h j hn'
          rw [wirePatch_outside _ _ _ _ hna] at hh
          exact hh
        · intro h j hj
          by_cases hja : ∃ i,e a i=j
          · obtain ⟨i,rfl⟩ := hja
            rw [wirePatch_at]
            rfl
          · rw [wirePatch_outside _ _ _ _ hja]
            apply h j
            intro b hb
            exact (List.mem_cons.1 hb).elim (fun he => he ▸ hja) (hj b)
      have hp :
          (as.map fun b => A b (wireSlice (e b) (wirePatch (e a) x (wireSlice (e a) y)))
            (wireSlice (e b) y)).prod =
          (as.map fun b => A b (wireSlice (e b) x) (wireSlice (e b) y)).prod := by
        congr 1
        apply List.map_congr_left
        intro b hb
        rw [wireSlice_patch_disjoint (hd b a (fun h => ha (h ▸ hb)))]
      simp only [he,hp,List.map_cons,List.prod_cons]
      split_ifs <;> simp
    · intro z _ hz
      rw [ih hn']
      have h : ¬FamilySpectators e as (wirePatch (e a) x z) y := by
        intro hs
        apply hz
        funext i
        have hna (b : α) (hb : b∈as) : ¬∃ j,e b j=e a i :=
          fun ⟨j,hj⟩ => hd b a (fun h => ha (h ▸ hb)) j i hj
        have hh := hs (e a i) hna
        rw [wirePatch_at] at hh
        exact hh
      rw [ite_eq_right h,mul_zero]
    · simp

/-- Product equality criterion for wire families covering the whole
physical register. -/
theorem wireFamilyProduct_apply_cover {α : Type*} {n : ℕ} {d : α → ℕ}
    (e : ∀ a, Fin (d a) ↪ Fin n) (A : ∀ a, Matrix (ABNOut (d a)) (ABNOut (d a)) ℂ)
    (hd : WireFamilyDisjoint e) (as : List α) (hn : as.Nodup)
    (hc : ∀ j : Fin n, ∃ a∈as, ∃ i, e a i=j) (x y : ABNOut n) :
    wireFamilyProduct e A as x y=(as.map fun a => A a (wireSlice (e a) x) (wireSlice (e a) y)).prod := by
  rw [wireFamilyProduct_apply e A hd as hn]
  have h : FamilySpectators e as x y := by
    intro j hj
    obtain ⟨a,ha,i,hi⟩ := hc j
    exact False.elim (hj a ha ⟨i,hi⟩)
  rw [ite_eq_left h]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
