module

public import TruthMines.Results.CliqueFreeFractional.Moments

/-!
# Sampling in graphs excluding a larger clique
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

universe u

variable {V : Type u}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}
variable {f : V → ℕ} {a c : ℝ} {m : ℕ}

/-- Fractional chromatic number o(d), in marginal form on ordered
vertex sets. The threshold is independent of the order of the graph. -/
def Sublinear (r : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} {G : SimpleGraph V}
    {f : V → ℕ} {S : Finset V}, Strict G f S → Avoids G S r → Bound G f S d →
      Achieves G S (fun _ => a / d)

local instance (priority := high) : DecidableEq (V ⊕ V) :=
  fun a b => Classical.propDecidable (a = b)

/-- Predecessor tags, plus a private tag for each vertex. -/
def tags (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (y : V) : Finset (V ⊕ V) :=
  insert (Sum.inr y) ((back G f S y).image Sum.inl)

theorem tag_bound (hd : 0 < d) (bound : Bound G f S (2*d)) (hx : x ∈ S) :
    #(tags G f S x) ≤ 3*d := by
  apply (card_insert_le _ _).trans
  have h : #((back G f S x).image (Sum.inl : V → V ⊕ V)) ≤ #(back G f S x) := card_image_le
  have := bound x hx
  omega

theorem common_le_tags (G : SimpleGraph V) (f : V → ℕ) (S : Finset V) (x y : V) :
    common G f S x y ≤ (#(tags G f S y ∩ tags G f S x) : ℝ) := by
  refine Nat.cast_le.mpr (card_le_card_of_injOn Sum.inl ?_
    (Set.injOn_of_injective Sum.inl_injective))
  intro i hi
  obtain ⟨hx,hy⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ hy),
    mem_insert_of_mem (mem_image_of_mem _ hx)⟩

private theorem group_free (hr : 2 ≤ r) (free : Avoids G S (r+1)) (h : U ⊆ S)
    (i : V ⊕ V) (tag : ∀ x ∈ U, i ∈ tags G f S x) : Avoids G U r := by
  intro T ht cl
  cases i with
  | inl z =>
    have prev {y} (hy : y ∈ U) : z ∈ back G f S y := by simpa [tags] using tag y hy
    have big := cl.insert (a := z) fun _ hx => (mem_back.mp (prev (ht hx))).2.1.symm
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #T by rw [cl.card_eq]; omega)
    exact free _ (insert_subset_iff.mpr ⟨(mem_back.mp (prev (ht hy))).1, ht.trans h⟩) big
  | inr z =>
    have eq {x} (hx : x ∈ T) : z = x := by simpa [tags] using tag x (ht hx)
    have small : #T ≤ 1 := card_le_one.mpr fun _ ha _ hb => (eq ha).symm.trans (eq hb)
    rw [cl.card_eq] at small
    omega

/-- At each step the old degree parameter d can be as large as needed
relative to the desired new one m. Thus induction on r supplies the
sampling fraction m/d in every group. -/
theorem improved_trial (hr : 2 ≤ r) (ih : Sublinear.{u} r) (hm : 0 < m) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} {G : SimpleGraph V} {f : V → ℕ}
      {S : Finset V}, Strict G f S → Avoids G S (r+1) → Bound G f S (2*d) →
      ∃ L : Law (Inside S), Trial G f S ((m:ℝ)/d) (1/(6*d)) L := by
  obtain ⟨n,ind⟩ := ih (2*(m:ℝ)) (by positivity)
  refine ⟨n+1, ?_⟩
  intro d h V G f S strict free bound
  have hd : 0 < d := by omega
  have size (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      (#(tags G f S x ∪ tags G f S y) : ℝ) ≤ 6*d := by
    have le := (card_union_le _ _).trans
      (Nat.add_le_add (tag_bound hd bound hx) (tag_bound hd bound hy))
    exact_mod_cast le.trans (show 3*d+3*d ≤ 6*d by omega)
  have group (i) (U) (sub : U ⊆ S) (mem : ∀ x ∈ U, i ∈ tags G f S x) :
      Achieves G U (fun _ => (m:ℝ)/d) := by
    have eq : 2*(m:ℝ) / ↑(2*d) = (m:ℝ)/d := by push_cast; field_simp
    rw [← eq]
    exact ind (2*d) (by omega) (strict.restrict sub)
      (group_free hr free sub i mem) (bound.restrict sub)
  obtain ⟨L,tag⟩ := by_tags (D := 6*(d:ℝ)) (F := tags G f S) (p := (m:ℝ)/d) (by positivity) (by positivity)
    (fun x _ => insert_nonempty _ _) size group
  refine ⟨L,tag.toThin,?_⟩
  intro y hy x hx
  obtain ⟨hx,e,_⟩ := mem_back.mp hx
  apply (tag.edge y hy x hx e).trans
  unfold allowance
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sub_le_sub_left
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (common_le_tags G f S x y) (by positivity)

end TruthMines.Results.CliqueFreeFractional
