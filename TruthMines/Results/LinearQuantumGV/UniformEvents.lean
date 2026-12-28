module
public import TruthMines.Results.LinearQuantumGV.UniformFibers

@[expose] public section
namespace TruthMines.Results.LinearQuantumGV

open Finset

theorem fraction_first {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (P : A → Prop) : fraction (fun a : A×B => P a.1) = fraction P := by
  have h : ∀ a : A×B, P a.1 ↔ P a.1 ∧ True := by simp
  rw [fraction_congr h, fraction_prod_event P (fun _ : B => True),
    fraction_eq_one_of_forall (fun _ : B => trivial),mul_one]

theorem fraction_second {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (P : B → Prop) : fraction (fun a : A×B => P a.2) = fraction P := by
  have h : ∀ a : A×B, P a.2 ↔ True ∧ P a.2 := by simp
  rw [fraction_congr h, fraction_prod_event (fun _ : A => True) P,
    fraction_eq_one_of_forall (fun _ : A => trivial),one_mul]

theorem fraction_addHom_event {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f) (P : B → Prop) :
    fraction (fun a => P (f a)) = fraction P := by
  classical
  let S : Finset A := univ.filter fun a => P (f a)
  let T : Finset B := univ.filter P
  have hmap : ∀ a∈S, f a∈T := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have hcard : S.card = ∑ b∈T,(S.filter fun a => f a=b).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have hfib (b : B) (hb : b∈T) :
      S.filter (fun a => f a=b) = univ.filter (fun a => f a=b) := by
    ext a
    have hPb := (Finset.mem_filter.mp hb).2
    simp [S]
    exact fun ha => by simpa [ha] using hPb
  rw [fraction_eq_filter,fraction_eq_filter]
  change (S.card:ℝ)/Fintype.card A = (T.card:ℝ)/Fintype.card B
  rw [hcard,Nat.cast_sum,Finset.sum_div]
  calc _ = ∑ b∈T, (1/(Fintype.card B:ℝ)) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [hfib b hb,← fraction_eq_filter]
        exact fraction_addHom_fiber f hf b
    _ = _ := by simp [div_eq_mul_inv]

theorem fraction_addHom_shift_event {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (f : A →+ B) (hf : Function.Surjective f)
    (v : B) (P : B → Prop) : fraction (fun a => P (v+f a)) = fraction P := by
  rw [fraction_addHom_event f hf (fun b => P (v+b))]
  let e : B ≃ B :=
    { toFun := fun b => v+b
      invFun := fun b => -v+b
      left_inv := by intro b; change -v+(v+b)=b; rw [← add_assoc,neg_add_cancel,zero_add]
      right_inv := by intro b; change v+(-v+b)=b; rw [← add_assoc,add_neg_cancel,zero_add] }
  exact fraction_equiv e P

end TruthMines.Results.LinearQuantumGV
