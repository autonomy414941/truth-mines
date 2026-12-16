import TruthMines.AffinePartitionHardness.PairCapacity

set_option autoImplicit false

namespace AffinePartitionPairCharge

/-- A capacity accounting lemma in which each extra preimage must be
paid for by two charged inputs. Unused output values are allowed. -/
theorem charged_capacity {α β : Type} [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (f : α → β) (charge : α → Bool)
    (hcover : ∀ x ∈ xs, f x ∈ ys)
    (hcap : ∀ y ∈ ys, 2 * ((xs.filter (fun x => f x == y)).length) ≤
      2 + (xs.filter (fun x => f x == y)).countP charge) :
    2 * xs.length ≤ 2 * ys.length + xs.countP charge := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons a as =>
      have h := hcover a (by simp)
      simp at h
  | cons y ys ih =>
    let p := fun x => f x == y
    let taken := xs.filter p
    let left := xs.filter (fun x => !p x)
    have hl : xs.length = taken.length + left.length := by
      simpa only [List.countP_true,taken,left] using
        (List.countP_eq_countP_filter_add xs (fun _ => true) p)
    have hc : xs.countP charge = taken.countP charge + left.countP charge :=
      List.countP_eq_countP_filter_add xs charge p
    have ht : 2*taken.length ≤ 2 + taken.countP charge := hcap y (by simp)
    have hleft : 2*left.length ≤ 2*ys.length + left.countP charge := by
      apply ih
      · intro x hx
        have hh := List.mem_filter.mp hx
        rcases List.mem_cons.mp (hcover x hh.1) with he|he
        · simp [p,he] at hh
        · exact he
      · intro z hz
        by_cases he : z = y
        · have hempty : left.filter (fun x => f x == z) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro x hx hx'
            obtain ⟨_,hn⟩ := List.mem_filter.mp hx
            simp [p,he] at hx' hn
            exact hn hx'
          simp [hempty]
        · have hkeep : left.filter (fun x => f x == z) = xs.filter (fun x => f x == z) := by
            unfold left
            rw [List.filter_filter]
            apply List.filter_congr
            intro x _
            by_cases hx' : f x = z
            · simp [hx',p,he]
            · simp [hx',p]
          rw [hkeep]
          exact hcap z (by simp [hz])
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
theorem charge_double_fibers {α β : Type} [BEq β] [LawfulBEq β]
    (xs : List α) (ys : List β) (f : α → β) (charge : α → Bool) (hn : xs.Nodup)
    (hcover : ∀ x ∈ xs, f x ∈ ys)
    (hcap : ∀ y, xs.countP (fun x => f x == y) ≤ 2)
    (hcharge : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → f a = f b → charge a = true) :
    2 * xs.length ≤ 2 * ys.length + xs.countP charge := by
  apply charged_capacity xs ys f charge hcover
  intro y _
  let zs := xs.filter (fun x => f x == y)
  change 2*zs.length ≤ 2+zs.countP charge
  have hc := hcap y
  rw [List.countP_eq_length_filter] at hc
  change zs.length ≤ 2 at hc
  have hd : zs.Nodup := hn.sublist List.filter_sublist
  cases hz : zs with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      have hnil : bs = [] := by simpa [hz] using hc
      subst bs
      have ha : a ∈ zs := by simp [hz]
      have hb : b ∈ zs := by simp [hz]
      have han := List.mem_filter.mp ha
      have hbn := List.mem_filter.mp hb
      have hne : a ≠ b := by simpa [hz] using hd
      have he := (beq_iff_eq.mp han.2).trans (beq_iff_eq.mp hbn.2).symm
      have hca := hcharge a han.1 b hbn.1 hne he
      have hcb := hcharge b hbn.1 a han.1 (Ne.symm hne) he.symm
      simp [hca,hcb]


/-- If every charged item belongs to a block with at most six items,
the total charge is bounded by six times the number of blocks. -/
theorem six_per_block {α β : Type} (xs : List α) (hn : xs.Nodup) (blocks : List β)
    (items : β → List α) (charge : α → Bool)
    (hc : ∀ x ∈ xs, charge x = true → ∃ b ∈ blocks, x ∈ items b)
    (hb : ∀ b ∈ blocks, (items b).length ≤ 6) :
    xs.countP charge ≤ 6 * blocks.length := by
  rw [List.countP_eq_length_filter]
  have hm : (xs.filter charge).length ≤ (blocks.flatMap items).length :=
    (hn.sublist List.filter_sublist).length_le_of_subset (fun x hx =>
      List.mem_flatMap.mpr (hc x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2))
  refine Nat.le_trans hm ?_
  clear hc hm
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have hh := hb b (by simp)
    have ht := ih (fun x hx => hb x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

#print axioms charged_capacity
#print axioms charge_double_fibers
#print axioms six_per_block
end AffinePartitionPairCharge
