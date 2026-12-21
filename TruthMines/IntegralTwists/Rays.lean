import TruthMines.IntegralTwists.Multiplicity

/-!
# The two rays of the integer line

Reflection of the input variable preserves both separability and the
local root counts. If there is a symmetry of the twist labels only
the positive ray contributes to the leading term.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def reflected (F : ℤ[X]) := F.comp (-X)

lemma simple_reflected {F : ℤ[X]} (hF : Simple F) : Simple (reflected F) := by
  obtain ⟨a,b,h⟩ := (separable_def' _).mp hF
  rw [Simple,reflected,map_comp,Polynomial.map_neg,map_X,separable_def']
  refine ⟨a.comp (-X),-b.comp (-X),?_⟩
  have he := congrArg (fun p : ℚ[X] => p.comp (-X)) h
  simp only [add_comp,mul_comp,one_comp] at he
  rw [derivative_comp,derivative_neg,derivative_X,neg_one_mul,neg_mul_neg]
  exact he

private lemma rho_reflected (F : ℤ[X]) (q : ℕ) : rho (reflected F) q = rho F q := by
  let r (i : ℕ) := (q-i)%q
  have hu (i : ℕ) (hi : i < q) : r i < q := Nat.mod_lt _ (by omega)
  have hr (i : ℕ) (hi : i < q) : r (r i) = i := by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp [r]
    unfold r
    rw [Nat.mod_eq_of_lt (by omega : q-i < q),show q-(q-i)=i by omega,Nat.mod_eq_of_lt hi]
  have he (i : ℕ) (hi : i < q) : q ∣ value (reflected F) i ↔ q ∣ value F (r i) := by
    rw [certifies,certifies,reflected,map_comp,Polynomial.map_neg,map_X,eval_comp,
      eval_neg,eval_X]
    unfold r
    rw [ZMod.natCast_mod,Nat.cast_sub hi.le,ZMod.natCast_self,zero_sub]
  rw [rho_eq_card,rho_eq_card]
  apply congrArg Nat.cast
  apply card_bij' (fun i _ => r i) (fun i _ => r i)
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (hu i (mem_range.mp ha)),(he i (mem_range.mp ha)).mp hb⟩
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    have hh := hu i (mem_range.mp ha)
    exact mem_filter.mpr ⟨mem_range.mpr hh, (he _ hh).mpr (by rwa [hr i (mem_range.mp ha)])⟩
  · intro i hi; exact hr i (mem_range.mp (mem_filter.mp hi).1)
  · intro i hi; exact hr i (mem_range.mp (mem_filter.mp hi).1)

lemma mass_reflected (F : ℤ[X]) (k y : ℕ) : mass (reflected F) k y = mass F k y := by
  simp only [mass,frequency,rho_reflected]

def point (b : Bool) (i : ℕ) : ℤ := if b then -(i : ℤ) else i

def branch (F : ℤ[X]) (b : Bool) := if b then reflected F else F

lemma branch_value (F : ℤ[X]) (b : Bool) (i : ℕ) :
    value (branch F b) i = (F.eval (point b i)).natAbs := by
  cases b <;> simp [value,branch,reflected,eval_comp,point]

lemma abs_point (b : Bool) (i : ℕ) : |(point b i : ℝ)| = i := by
  cases b <;> simp [point]

def used (F : ℤ[X]) (k : ℕ) (b : Bool) := b = false ∨ ¬∃ c, Mirror F k c

def back (F : ℤ[X]) (k : ℕ) : ℝ := if used F k true then 1 else 0

lemma back_bounds (F : ℤ[X]) (k : ℕ) : 0 ≤ back F k ∧ back F k ≤ 1 := by
  unfold back; split <;> norm_num

lemma side_outside {F : ℤ[X]} (hn : 0 < F.natDegree) (k : ℕ) :
    ∃ L : ℕ, ∀ b : Bool, ∀ i ≥ L, Side F k (point b i) ↔ used F k b := by
  by_cases hm : ∃ c, Mirror F k c
  · obtain ⟨c,hc⟩ := hm
    refine ⟨c.natAbs+1,?_⟩
    intro b i hi
    have h : Side F k (point b i) ↔ c ≤ point b i + point b i := by
      exact ⟨fun h => h c hc,fun h d hd => by rw [mirror_unique hn hd hc]; exact h⟩
    have he : ∃ c, Mirror F k c := ⟨c,hc⟩
    rw [h,used]
    cases b <;> simp [point,he] <;> omega
  · refine ⟨0,fun _ _ _ => ⟨fun _ => Or.inr hm,fun _ c hc => (hm ⟨c,hc⟩).elim⟩⟩

def ray (s : Finset ℤ) (N : ℕ) (b : Bool) :=
  #((range N).filter (fun i => point b i ∈ s))

lemma ray_count {s : Finset ℤ} {N : ℕ} (h : ∀ x ∈ s, |(x : ℝ)| < N) :
    #s ≤ ray s N false + ray s N true ∧ ray s N false + ray s N true ≤ #s + 1 := by
  let t (b : Bool) := ((range N).filter (fun i => point b i ∈ s)).image (point b)
  have hm (b : Bool) (x : ℤ) : x ∈ t b ↔ x ∈ s ∧ x = point b x.natAbs := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨(mem_filter.mp hi).2,by cases b <;> simp [point]⟩
    · rintro ⟨hx,he⟩
      have hl : x.natAbs < N := by
        have hu := h x hx
        rw [he,abs_point] at hu
        exact_mod_cast hu
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr hl,he ▸ hx⟩,he.symm⟩
  have hu : t false ∪ t true = s := by
    ext x
    rw [mem_union,hm,hm,← and_or_left]
    exact and_iff_left_of_imp (fun _ => Int.natAbs_eq x)
  have hi : #(t false ∩ t true) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    simp [hm,point] at hx hz
    omega
  have hc (b : Bool) : #(t b) = ray s N b := by
    apply card_image_of_injective
    cases b <;> simp [point,Function.Injective]
  have hh := card_union_add_card_inter (t false) (t true)
  rw [hu,hc,hc] at hh
  omega

end IntegralTwists
