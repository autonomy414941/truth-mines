module

public import TruthMines.SampleCompression.Vote

/-!
# Reduction to finite families of error patterns

Restrict the concept class to the given sample and flip each coordinate by
its sample label. This gives a finite family containing the all-zero pattern.
The decoder does not know this family. It can select a fixed representative
in the original class for every labeling of the retained points. Hence a
trace that works for *all* its extensions suffices.
-/

@[expose] public section

namespace TruthMines.SampleCompression

open Finset
open scoped Classical

/-- Some trace on `U` has only good extensions on each challenge. The trace
may depend on the challenge, but `U` must work simultaneously for all of them. -/
def GoodTraces {Y : Type*} (F : Set (Y → Bool)) (U : Finset Y) (k : ℕ) : Prop :=
  ∀ B : Multiset Y, B.card = 8 * k →
    ∃ f ∈ F, ∀ g ∈ F, (∀ i ∈ U, g i = f i) →
      6 * k ≤ (B.filter fun i => g i = false).card

/-- The outstanding finite combinatorial condition for this approach. -/
def TraceTest (A : ℕ) : Prop :=
  ∀ n d : ℕ, 1 ≤ d → ∀ F : Set (Fin n → Bool), (fun _ => false) ∈ F →
    (∀ D, Shattered F D → D.card ≤ d) →
      ∃ U : Finset (Fin n), U.card ≤ A * d ∧ GoodTraces F U (A * d)

variable {X : Type*}

private theorem representatives (H : Set (X → Bool)) :
    ∃ pool : Sample X → Finset (X → Bool), ∀ U, (pool U).card ≤ 2 ^ U.card ∧
      ∀ h ∈ H, ∃ g ∈ pool U, g ∈ H ∧ ∀ z ∈ U, g z.1 = h z.1 := by
  let pick (U : Sample X) (p : ↥U → Bool) : X → Bool :=
    if e : ∃ h ∈ H, ∀ z : ↥U, h z.val.1 = p z then e.choose else fun _ => false
  refine ⟨fun U => univ.image (pick U), fun U => ⟨?_, ?_⟩⟩
  · exact card_image_le.trans (by simp)
  · intro h hh
    let p : ↥U → Bool := fun z => h z.val.1
    have e : ∃ f ∈ H, ∀ z : ↥U, f z.val.1 = p z := ⟨h, hh, fun _ => rfl⟩
    refine ⟨pick U p, mem_image_of_mem _ (mem_univ _), ?_⟩
    simp only [pick, dite_eq_left e]
    exact ⟨e.choose_spec.1, fun z hz => e.choose_spec.2 ⟨z, hz⟩⟩

private def errors {n : ℕ} (a : Fin n → X × Bool) (h : X → Bool) (i : Fin n) : Bool :=
  h (a i).1 ^^ (a i).2

private theorem errors_vc {n d : ℕ} {a : Fin n → X × Bool}
    (hinj : Function.Injective fun i => (a i).1) {H : Set (X → Bool)}
    (hd : ∀ D, Shattered H D → D.card ≤ d) :
    ∀ D, Shattered (errors a '' H) D → D.card ≤ d := by
  intro D hD
  rw [← card_image_of_injective D hinj]
  apply hd
  intro lab
  obtain ⟨_, ⟨h, hh, rfl⟩, fit⟩ := hD (errors a lab)
  refine ⟨h, hh, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have he := fit i hi
  unfold errors at he
  cases ho : (a i).2 <;> simp [ho] at he <;> exact he

private theorem errors_hits {n : ℕ} (a : Fin n → X × Bool) (h : X → Bool)
    (B : Multiset (Fin n)) :
    hits h (B.map a) = (B.filter fun i => errors a h i = false).card := by
  unfold hits
  rw [Multiset.filter_map, Multiset.card_map]
  apply congrArg Multiset.card
  apply Multiset.filter_congr
  intro i _
  simp only [Function.comp_apply, errors]
  cases h (a i).1 <;> cases (a i).2 <;> decide

theorem TraceTest.pools {A d : ℕ} (test : TraceTest A) {H : Set (X → Bool)}
    (hd : 1 ≤ d) (vc : ∀ D, Shattered H D → D.card ≤ d) : HasPools H (A * d) := by
  obtain ⟨pool, hpool⟩ := representatives H
  refine ⟨pool, ?_⟩
  rintro S ⟨h, hh, fit⟩
  let e := S.equivFin
  let a := fun i => (e.symm i).val
  have ha (i) : a i ∈ S := (e.symm i).prop
  have hinj : Function.Injective fun i => (a i).1 := by
    intro i j eq
    apply e.symm.injective
    apply Subtype.ext
    exact Prod.ext eq (((fit _ (ha i)).symm.trans (congrArg h eq)).trans (fit _ (ha j)))
  have zero : (fun _ => false) ∈ errors a '' H := by
    refine ⟨h, hh, funext fun i => ?_⟩
    simp [errors, fit _ (ha i)]
  obtain ⟨V, hsize, good⟩ := test _ _ hd _ zero (errors_vc hinj vc)
  let U := V.image a
  have bound : U.card ≤ A * d := card_image_le.trans hsize
  refine ⟨U, image_subset_iff.mpr (fun i _ => ha i), bound,
    (hpool U).1.trans (Nat.pow_le_pow_right (by decide) bound), ?_⟩
  intro B hB len
  let lift := fun z : {z // z ∈ B} => e ⟨z.val, hB _ z.prop⟩
  let C := B.attach.map lift
  have eq : C.map a = B := by
    rw [show C = B.attach.map lift from rfl, Multiset.map_map]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.attach_map_val B)
    intro z _
    simp [lift, a]
  obtain ⟨_, ⟨f, hf, rfl⟩, works⟩ := good C (by simp [C, len])
  obtain ⟨g, hg, hgH, agree⟩ := (hpool U).2 f hf
  refine ⟨g, hg, ?_⟩
  rw [← eq, errors_hits]
  exact works _ ⟨g, hgH, rfl⟩ fun i hi => by
    simp only [errors, agree _ (mem_image_of_mem a hi)]

/-- A positive answer to the finite trace question implies the full
conjecture, including arbitrary infinite domains and concept classes. -/
theorem linear_of_traceTest {A : ℕ} (hA : 1 ≤ A) (test : TraceTest A) :
    LinearCompression := by
  refine ⟨35 * A, by omega, ?_⟩
  intro X H d _ hd hv
  refine ⟨9 * (A * d), 26 * (A * d), ?_, (test.pools hd hv.1).scheme (Nat.mul_pos hA hd)⟩
  rw [Nat.mul_assoc]
  omega

end TruthMines.SampleCompression
