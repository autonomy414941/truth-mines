import TruthMines.CoincidingCyclesReset.CoincidingCycles

namespace TruthMines.CoincidingCyclesReset
open TruthMines.CernyCubicResetBound

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]
variable (A : Automaton Q α)

def guardReach (Γ : Set α) (fixed start : Q) : Set Q :=
  {x | ∃ w : List α, WordIn {a ∈ Γ | fixed ∉ movedSet A a} w ∧ A.eval start w = x}

theorem guardReach_mem_self (Γ : Set α) (fixed start : Q) :
    start ∈ guardReach A Γ fixed start :=
  ⟨[], wordIn_nil _, rfl⟩

theorem guardReach_support_mem_of_intersects
    {Γ : Set α} {fixed start x y : Q} {a : α}
    (hCycle : IsSingleCycle A a) (ha : a ∈ Γ)
    (hFixed : fixed ∉ movedSet A a)
    (hx : x ∈ guardReach A Γ fixed start)
    (hxa : x ∈ movedSet A a) (hya : y ∈ movedSet A a) :
    y ∈ guardReach A Γ fixed start := by
  obtain ⟨i, _, hi⟩ := hCycle.exists_lt_iterStep_eq hxa hya
  obtain ⟨w, hw, he⟩ := hx
  refine ⟨w ++ List.replicate i a, wordIn_append hw (wordIn_replicate (show a ∈ {b ∈ Γ | fixed ∉ movedSet A b} from ⟨ha, hFixed⟩) i), ?_⟩
  rw [Automaton.eval_append, he, eval_replicate, hi]

theorem guardReach_crossing_support
    {Γ : Set α} {fixed start x y : Q} {a : α}
    (hCycle : IsSingleCycle A a) (ha : a ∈ Γ)
    (hx : x ∈ guardReach A Γ fixed start)
    (hy : y ∉ guardReach A Γ fixed start)
    (hxa : x ∈ movedSet A a) (hya : y ∈ movedSet A a) :
    fixed ∈ movedSet A a := by
  by_contra hn
  exact hy (guardReach_support_mem_of_intersects A hCycle ha hn hx hxa hya)

#print axioms guardReach_crossing_support

end TruthMines.CoincidingCyclesReset

namespace TruthMines.CoincidingCyclesReset
open TruthMines.CernyCubicResetBound
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

def exteriorLetters (Γ : Set α) (K : Set Q) : Set α :=
  {a ∈ Γ | ∃ x ∈ movedSet A a, x ∉ K}

theorem exterior_reaches_guard
    {Γ : Set α} (hΓ : ∀ a ∈ Γ, IsSingleCycle A a)
    {g u : Q} (K : Set Q) (hK : K = guardReach A Γ g u)
    {x : Q} (hx : x ∉ K) {w : List α} (hw : WordIn Γ w)
    (he : A.eval x w = g) :
    ∃ w' : List α, WordIn (exteriorLetters A Γ K) w' ∧ A.eval x w' = g := by
  induction w generalizing x with
  | nil => exact ⟨[], wordIn_nil _, he⟩
  | cons a w ih =>
    have ha := hw a (by simp)
    have hw' : WordIn Γ w := fun b hb => hw b (by simp [hb])
    rw [Automaton.eval_cons] at he
    by_cases hstep : A.step x a ∈ K
    · have hxa : x ∈ movedSet A a := by
        by_contra hn
        exact hx ((step_eq_self_of_not_mem_movedSet A hn) ▸ hstep)
      have hya := (hΓ a ha).step_mem_of_mem hxa
      have hguard : g ∈ movedSet A a := by
        exact guardReach_crossing_support A (hΓ a ha) (a := a) ha
          (by simpa only [hK] using hstep) (by simpa only [hK] using hx) hya hxa
      obtain ⟨i, _, hi⟩ := (hΓ a ha).exists_lt_iterStep_eq hxa hguard
      refine ⟨List.replicate i a, wordIn_replicate ?_ i, ?_⟩
      · exact ⟨ha, x, hxa, hx⟩
      · rwa [eval_replicate]
    · by_cases ha' : a ∈ exteriorLetters A Γ K
      · obtain ⟨z, hz, hze⟩ := ih hstep hw' he
        exact ⟨a :: z, by simpa using wordIn_append (wordIn_singleton ha') hz,
          by rwa [Automaton.eval_cons]⟩
      · have hs : A.step x a = x := by
          apply step_eq_self_of_not_mem_movedSet A
          exact fun hh => ha' ⟨ha, x, hh, hx⟩
        rw [hs] at he
        exact ih hx hw' he

#print axioms exterior_reaches_guard
end TruthMines.CoincidingCyclesReset

namespace TruthMines.CoincidingCyclesReset
open TruthMines.CernyCubicResetBound
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α)

theorem reverse_reachable_singleCycles
    {Γ : Set α} (hΓ : ∀ a ∈ Γ, IsSingleCycle A a)
    {w : List α} (hw : WordIn Γ w) (x : Q) :
    ∃ z : List α, WordIn Γ z ∧ A.eval (A.eval x w) z = x := by
  induction w generalizing x with
  | nil => exact ⟨[], wordIn_nil _, rfl⟩
  | cons a w ih =>
    have ha := hw a (by simp)
    have hw' : WordIn Γ w := fun b hb => hw b (by simp [hb])
    obtain ⟨z, hz, hze⟩ := ih hw' (A.step x a)
    by_cases hx : x ∈ movedSet A a
    · obtain ⟨i, _, hi⟩ := (hΓ a ha).exists_lt_iterStep_eq ((hΓ a ha).step_mem_of_mem hx) hx
      refine ⟨z ++ List.replicate i a, wordIn_append hz (wordIn_replicate ha i), ?_⟩
      rw [Automaton.eval_cons, Automaton.eval_append, hze, eval_replicate, hi]
    · refine ⟨z, hz, ?_⟩
      rw [Automaton.eval_cons, hze, step_eq_self_of_not_mem_movedSet A hx]

theorem exterior_support_reaches_guard
    {Γ : Set α} (hΓ : HasCoincidingCycles A Γ)
    {g u x : Q} {a : α}
    (ha : a ∈ exteriorLetters A Γ (guardReach A Γ g u))
    (hxa : x ∈ movedSet A a) :
    ∃ w' : List α, WordIn (exteriorLetters A Γ (guardReach A Γ g u)) w' ∧
      A.eval x w' = g := by
  by_cases hx : x ∈ guardReach A Γ g u
  · obtain ⟨hΓa, y, hya, hy⟩ := ha
    have hg := guardReach_crossing_support A (hΓ.singleCycle a hΓa) hΓa hx hy hxa hya
    obtain ⟨i, _, hi⟩ := (hΓ.singleCycle a hΓa).exists_lt_iterStep_eq hxa hg
    exact ⟨List.replicate i a, wordIn_replicate (show a ∈ exteriorLetters A Γ (guardReach A Γ g u) from ⟨hΓa, y, hya, hy⟩) i,
      (eval_replicate A a i x).trans hi⟩
  · obtain ⟨w, hw, he⟩ := hΓ.stronglyConnected x g
    exact exterior_reaches_guard A hΓ.singleCycle _ rfl hx hw he

theorem exterior_connected_on_union
    {Γ : Set α} (hΓ : HasCoincidingCycles A Γ)
    {g u x y : Q} {a b : α}
    (ha : a ∈ exteriorLetters A Γ (guardReach A Γ g u))
    (hb : b ∈ exteriorLetters A Γ (guardReach A Γ g u))
    (hxa : x ∈ movedSet A a) (hyb : y ∈ movedSet A b) :
    ∃ w' : List α, WordIn (exteriorLetters A Γ (guardReach A Γ g u)) w' ∧
      A.eval x w' = y := by
  obtain ⟨wx, hwx, hex⟩ := exterior_support_reaches_guard A hΓ ha hxa
  obtain ⟨wy, hwy, hey⟩ := exterior_support_reaches_guard A hΓ hb hyb
  obtain ⟨z, hz, hez⟩ := reverse_reachable_singleCycles A
    (fun c hc => hΓ.singleCycle c hc.1) hwy y
  refine ⟨wx ++ z, wordIn_append hwx hz, ?_⟩
  rw [hey] at hez
  rwa [Automaton.eval_append, hex]
#print axioms exterior_connected_on_union
end TruthMines.CoincidingCyclesReset
