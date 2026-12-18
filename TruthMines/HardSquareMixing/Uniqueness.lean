module

public import TruthMines.HardSquareMixing.Condition

/-!
# A finite test for hard-square uniqueness

A balanced test has the same expectation in the two extremal limits.
Project it onto an even shell by exact conditional averaging. If adding
an occupied site strictly lowers the projection whenever the set of blocked
sites changes, both phases have the same marginal at the origin.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing
noncomputable section

open Filter Topology

/-- All obligations are finite for the specified patches and test tables.
The last condition concerns only comparable pairs differing in one bit. -/
structure ShellTest (t : ℝ) (U B : Region) (f : Observable) : Prop where
  surround : Surrounds U B
  center : 0 ∈ U
  even : ∀ v ∈ B, color v = true
  localTest : Reads (U ∪ B) f
  paired : Balanced f
  check : ∀ J ⊆ B, ∀ v ∈ B, v ∉ J →
    let g := inside (uniform t) U f
    (allowed U (insert v J) = allowed U J ∧ g (insert v J) = g J) ∨
      g (insert v J) < g J

variable {a : Site → ℝ} {U B J : Region} {f : Observable} {t : ℝ}

lemma finite_gap {α : Type} (s : Finset α) (d : α → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, 0 < d x → r ≤ d x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨r',hp,hle,he⟩ : ∃ r', 0 < r' ∧ r' ≤ r ∧ (0 < d x → r' ≤ d x) := by
      by_cases hx : 0 < d x
      · exact ⟨min r (d x),lt_min hr hx,min_le_left _ _,fun _ => min_le_right _ _⟩
      exact ⟨r,hr,le_rfl,fun hh => False.elim (hx hh)⟩
    refine ⟨r',hp,?_⟩
    intro y hy hd
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact he hd
    exact hle.trans (h y hy hd)

lemma inside_occ (ha : 0 ≤ a) (U J : Region) :
    inside a U (occupied 0) J ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← average_const ha (allowed U J) 0]
    apply average_le ha
    intro I _
    simp [occupied]
    split <;> simp
  · rw [← average_const ha (allowed U J) 1]
    apply average_le ha
    intro I _
    simp [occupied]
    split <;> simp

lemma ShellTest.orders (ht : 0 ≤ t) (h : ShellTest t U B f) :
    ∃ r : ℝ, 0 < r ∧ Rises false (fun I =>
      onShell (uniform t) U B f I + r * onShell (uniform t) U B (occupied 0) I) := by
  let a := uniform t
  let g := inside a U f
  let m := inside a U (occupied 0)
  let d := fun p : Region × Site => g p.1 - g (insert p.2 p.1)
  obtain ⟨r,hr,gap⟩ := finite_gap (B.powerset ×ˢ B) d
  have ha := uniform_nonneg ht
  have aux (J : Region) (hj : J ⊆ B) (v : Site) (hv : v ∈ B) (hi : v ∉ J) :
      g (insert v J) + r*m (insert v J) ≤ g J + r*m J := by
    rcases h.check J hj v hv hi with ⟨hw,he⟩|he
    · have h₀ : (0 : Site) ∉ B := fun h₀ => Finset.disjoint_left.mp h.surround.disjoint h.center h₀
      have hh (X : Region) (hx : X ⊆ B) :
          m X = average a (allowed U X) (occupied 0) := by
        have hn : (0 : Site) ∉ X := fun hz => h₀ (hx hz)
        unfold m inside
        congr 1
        funext K
        simp [occupied,hn]
      change g (insert v J) = g J at he
      rw [he,hh _ hj,hh _ (Finset.insert_subset_iff.mpr ⟨hv,hj⟩),hw]
    · have hm : r ≤ g J - g (insert v J) :=
        gap (J,v) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hj,hv⟩) (sub_pos.mpr he)
      have hm₁ : r*m (insert v J) ≤ r :=
        mul_le_of_le_one_right hr.le (inside_occ ha U (insert v J)).2
      have hm₂ : 0 ≤ r*m J := mul_nonneg hr.le (inside_occ ha U J).1
      linarith
  refine ⟨r,hr,?_⟩
  intro I v hv
  change (color v = false → g (I ∩ B) + r*m (I ∩ B) ≤ g (insert v I ∩ B) +
    r*m (insert v I ∩ B)) ∧ (color v ≠ false →
    g (insert v I ∩ B) + r*m (insert v I ∩ B) ≤ g (I ∩ B) + r*m (I ∩ B))
  by_cases hb : v ∈ B
  · have eq : insert v I ∩ B = insert v (I ∩ B) := by ext; simp; grind
    rw [eq]
    exact ⟨by simp [h.even v hb], fun _ => aux _ Finset.inter_subset_right v hb
      (fun he => hv (Finset.mem_inter.mp he).1)⟩
  · have eq : insert v I ∩ B = I ∩ B := by ext; simp; grind
    simp [eq]

lemma combo (ha : 0 ≤ a) (h : Surrounds U B)
    {g : Observable} (hf : Reads (U ∪ B) f) (hg : Reads (U ∪ B) g) (r : ℝ) (b : Bool) :
    phase a b (fun I => onShell a U B f I + r * onShell a U B g I) =
      phase a b f + r * phase a b g := by
  have ht := reads_shell a U B f
  have hm := reads_shell a U B g
  rw [phase_add ha b ht (hm.scale r),phase_scale ha b r hm,
    ← h.phase_eq ha hf b,← h.phase_eq ha hg b]

lemma rises_origin : Rises true (occupied 0) := by
  intro I v hv
  by_cases h₀ : v = 0
  · subst v
    simp [color,occupied,hv]
  · simp [occupied,Ne.symm h₀]

lemma ShellTest.origin (ht : 0 ≤ t) (h : ShellTest t U B f) :
    phase (uniform t) true (occupied 0) = phase (uniform t) false (occupied 0) := by
  have ha := uniform_nonneg ht
  have hl := (reads_occupied 0).enlarge (show ({0} : Region) ⊆ U ∪ B from
    Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ h.center))
  obtain ⟨r,hr,hf⟩ := h.orders ht
  have htst := reads_shell (uniform t) U B f
  have hm := reads_shell (uniform t) U B (occupied 0)
  have he := phase_order ha (htst.plus (hm.scale r)) hf
  have hl' := combo ha h.surround h.localTest hl r
  simp only [Bool.not_false,hl',(h.paired.agree ht).2] at he
  have low := phase_order ha (reads_occupied 0) rises_origin
  simp only [Bool.not_true] at low
  have high := le_of_add_le_add_left he
  have htop := le_of_mul_le_mul_left high hr
  exact le_antisymm htop low

/-- Every cylinder expectation has a common thermodynamic limit over
*all* finite induced regions ordered by inclusion. In particular removing
sites blocked by arbitrary exterior boundary conditions gives this limit. -/
theorem ShellTest.convergence (ht : 0 ≤ t) (h : ShellTest t U B f)
    {K : Region} {F : Observable} (hF : Reads K F) :
    ∃ r : ℝ, Tendsto (fun V => average (uniform t) V F) atTop (𝓝 r) :=
  local_convergence (uniform_nonneg ht) (sites_agree ht (h.origin ht)) hF

end
end TruthMines.HardSquareMixing
