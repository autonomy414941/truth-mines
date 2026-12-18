import TruthMines.ParityPolicy.Tables

/-!
Squarefree algebraic normal form, given by its support. Each monomial
uses a single table. Affine restrictions do not require re-expansion.
-/

open Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type}

abbrev ANF (ι : Type) := Finset (Finset ι)

def monomial (s : Finset ι) (x : Bits ι) := ∏ i ∈ s, x i

def anf (A : ANF ι) (x : Bits ι) := ∑ s ∈ A, monomial s x

def maxDegree (A : ANF ι) := A.sup Finset.card

private theorem diff_zero (l : List (Bits ι)) : diff l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [diff,ih,delta,funext_iff]

private theorem diff_add (l : List (Bits ι)) (f g : Bits ι → Bit) :
    diff l (f+g) = diff l f + diff l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [diff,ih,diff,diff]
    funext x
    simp only [delta,Pi.add_apply,add_add_add_comm]

private theorem add_degree {f g : Bits ι → Bit} {d : ℕ} (h : Degree f d) (hg : Degree g d) :
    Degree (f+g) d := by
  intro l hl
  rw [diff_add,h l hl,hg l hl,add_zero]

private theorem step_degree {f : Bits ι → Bit} {d : ℕ} (h : ∀ a, Degree (delta a f) d) :
    Degree f (d+1) := by
  rintro (_|⟨a,l⟩) hl
  · simp at hl
  · rw [diff,← diff_delta]
    exact h a l (Nat.succ.inj hl)

private theorem degree_coord {f : Bits ι → Bit} {d : ℕ} (h : Degree f d) (i : ι) :
    Degree (fun x => x i * f x) (d+1) := by
  induction d generalizing f with
  | zero =>
    apply step_degree
    intro a
    have he : delta a (fun x => x i * f x) = fun _ => a i * f 0 := by
      funext x
      simp only [delta,Pi.add_apply,constant_of_degree_zero h,add_mul]
      rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    rw [he]
    rintro (_|⟨b,_|⟨c,l⟩⟩) hl <;> simp [diff,delta,funext_iff,CharTwo.add_self_eq_zero] at *
  | succ d ih =>
    apply step_degree
    intro a
    have hshift : Degree (fun x => a i * f (x+a)) (d+1) := by
      rcases bit_cases (a i) with ha | ha
      · simp only [ha,zero_mul]
        exact fun l _ => diff_zero l
      rw [ha]
      intro l hl
      funext x
      simp only [one_mul]
      exact (diff_affine l f (LinearMap.id : Bits ι →ₗ[Bit] Bits ι) a x).trans
        (congrFun (h _ (by rw [List.length_map]; exact hl)) _)
    have he : delta a (fun x => x i * f x) =
        (fun x => x i * delta a f x) + (fun x => a i * f (x+a)) := by
      funext x
      simp only [delta,Pi.add_apply,add_mul,mul_add,add_right_comm]
    rw [he]
    exact add_degree (ih (h.delta a)) hshift

theorem monomial_degree (s : Finset ι) (d : ℕ) (h : s.card ≤ d) :
    Degree (monomial s) d := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    rintro (_|⟨a,l⟩) hl
    · simp at hl
    rw [diff,← diff_delta]
    have he : delta a (monomial (∅ : Finset ι)) = 0 := by
      funext x
      simp [delta,monomial,CharTwo.add_self_eq_zero]
    rw [he,diff_zero]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at h
    cases d with
    | zero => omega
    | succ d =>
      have he : monomial (insert i s) = fun x => x i * monomial s x := by
        funext x
        rw [monomial,Finset.prod_insert hi]; rfl
      rw [he]
      exact degree_coord (ih _ (by omega)) i

theorem anf_degree (A : ANF ι) (d : ℕ) (h : maxDegree A ≤ d) : Degree (anf A) d := by
  classical
  rw [maxDegree,Finset.sup_le_iff] at h
  induction A using Finset.induction_on with
  | empty =>
    have he : anf (∅ : ANF ι) = 0 := by funext x; simp [anf]
    rw [he]
    exact fun l _ => diff_zero l
  | @insert s A hs ih =>
    have he : anf (insert s A) = monomial s + anf A := by
      funext x
      simp [anf,hs]
    rw [he]
    exact add_degree (monomial_degree _ _ (h _ (Finset.mem_insert_self _ _)))
      (ih fun t ht => h _ (Finset.mem_insert_of_mem ht))

private def slot {d : ℕ} {s : Finset ι} (h : s.card ≤ d) : s ↪ Fin d :=
  (Function.Embedding.nonempty_of_card_le (show Fintype.card s ≤ Fintype.card (Fin d) by
    simpa using h)).some

private def address {d : ℕ} {s : Finset ι} (h : s.card ≤ d) : Bits ι →ₗ[Bit] Bits (Fin d) where
  toFun x := ∑ i : s, Pi.single (slot h i) (x i)
  map_add' _ _ := by simp [Pi.single_add,Finset.sum_add_distrib]
  map_smul' c x := by rcases bit_cases c with rfl | rfl <;> simp

private theorem address_slot {d : ℕ} {s : Finset ι} (h : s.card ≤ d)
    (x : Bits ι) (i : s) : address h x (slot h i) = x i := by
  classical
  simp [address,Finset.sum_apply,Pi.single_apply]

def encode (A : ANF ι) (d : ℕ) (h : maxDegree A ≤ d) : Tables ι A (Fin d) :=
  let hs (s : A) : s.val.card ≤ d := (Finset.le_sup (f := Finset.card) s.prop).trans h
  { loc := fun s => address (hs s)
    data := fun p => ∏ i : p.1.val, p.2 (slot (hs p.1) i) }

theorem encode_value (A : ANF ι) (d : ℕ) (h : maxDegree A ≤ d) :
    (encode A d h).value = anf A := by
  funext x
  rw [Tables.value,Tables.read,anf,Finset.sum_subtype A (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [monomial,Finset.prod_subtype s.val (fun _ => Iff.rfl)]
  exact Finset.prod_congr rfl fun i _ => address_slot _ _ _

end

end TruthMines.ParityPolicy
