module

public import TruthMines.Results.StrictStability.Lookup
public import Mathlib.Computability.Primrec.List

/-!
The controller and the rational clock can be chosen by existence alone.
Their contribution is a function on a *fixed finite domain*. We prove
primitive recursiveness of the entire nested list of reduced fractions
as the input varies.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

private theorem primrec_two_pow : Primrec (fun n : ℕ => 2^n : ℕ → ℕ) := by
  have hb : Primrec₂ (fun (_ x : ℕ) => x*2) :=
    Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1) hb).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply',pow_succ,ih]

private theorem primrec_address {q : ℕ} (h : 0 < q) :
    Primrec (fun a : (ℕ × ℕ) × ℕ => address h a.1.1 a.1.2 a.2) := by
  have hi : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun a : (ℕ × ℕ) × ℕ => a.2) := Primrec.snd
  have hm : Primrec (fun a : (ℕ × ℕ) × ℕ => 2^a.1.1 : (ℕ × ℕ) × ℕ → ℕ) :=
    primrec_two_pow.comp (Primrec.fst.comp Primrec.fst)
  have he : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2 / q + 1) :=
    Primrec.nat_add.comp (Primrec.nat_div.comp hi (Primrec.const q)) (Primrec.const 1)
  have hr := Primrec.nat_mod.comp he hm
  have hf : Primrec (residue h) :=
    Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const q))
  exact (hf.comp hi).pair ((hf.comp hj).pair
    ((Primrec.eq.comp hr (Primrec.const 0)).decide.pair
    ((Primrec.eq.comp (Primrec.nat_mod.comp he (Primrec.const 2))
      (Primrec.const 0)).not.decide.pair
    (Primrec.eq.comp (Primrec.nat_div.comp hj (Primrec.const q)) hr).decide)))

private theorem primrec_tabulate {α β : Type} [Primcodable α] [Primcodable β]
    {d : α → ℕ} {f : α → ℕ → β} (hd : Primrec d) (hf : Primrec₂ f) :
    Primrec (fun a => List.ofFn fun i : Fin (d a) => f a i.val) := by
  refine (Primrec.list_map (Primrec.list_range.comp hd) hf).of_eq ?_
  intro a
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem primrec_square {β : Type} [Primcodable β] {d : ℕ → ℕ} (hd : Primrec d)
    (f : ℕ → ℕ → ℕ → β)
    (hf : Primrec (fun a : (ℕ × ℕ) × ℕ => f a.1.1 a.1.2 a.2)) :
    Primrec (fun a => List.ofFn fun i : Fin (d a) =>
      List.ofFn fun j : Fin (d a) => f a i.val j.val) := by
  apply primrec_tabulate (f := fun a i =>
    List.ofFn fun j : Fin (d a) => f a i j.val) hd
  exact primrec_tabulate (f := fun a : ℕ × ℕ => fun j => f a.1 a.2 j)
    (hd.comp Primrec.fst) hf

variable {E I U : Type} [Fintype E] [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

theorem display_primrec (D : Device E I) (A : ClockMatrix U) :
    Primrec (fun n : ℕ => table (display D A (2^n))) := by
  let : Nonempty U := A.states
  suffices hh : Primrec (fun m => table (display D A m)) from hh.comp primrec_two_pow
  apply Primrec.list_ofFn (f := fun e m =>
    List.ofFn fun i => List.ofFn fun j => fraction (display D A m e i j))
  intro e
  have ht := Primrec.dom_finite (lookup D A ((Fintype.equivFin _).symm e))
  have hd := Primrec.nat_mul.comp primrec_two_pow (Primrec.const (width I U))
  refine (primrec_square hd (fun m i j => lookup D A ((Fintype.equivFin _).symm e)
    (address (width_pos I U) m i j)) (ht.comp (primrec_address _))).of_eq ?_
  intro m
  simp only [lookup_eq]

end TruthMines.Results.StrictStability
