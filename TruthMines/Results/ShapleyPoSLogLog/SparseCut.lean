module

public import TruthMines.Results.ShapleyPoSLogLog.CutSampling

/-!
# Asymmetric Sparse-Cut Decomposition of a Port Network

Given a port set `U`, heavy equilibrium segments `Heavy`, light equilibrium segments `Light`,
OPT links `Opt`, and players with equilibrium and OPT itineraries, recursively splits any region
`W : Finset U` admitting a proper nonempty cut `(S, T)` (`|S| ≤ |T|`) that crosses `0` fixed
links (`Heavy ∪ Opt`) and `< B` active movable steps:
- `S`-based crossing players are dropped onto their `S`-internal OPT path;
- `T`-based crossing players have their `S`-excursions suppressed into single movable steps in `T`.

The resulting leaf partition satisfies:
1. Every leaf has fixed+movable min-cut `≥ B` (matching `CutSampling.exists_cut_preserving_coloring`);
2. Every OPT link is used by at most `B * Nat.log 2 (Fintype.card U)` dropped players;
3. Every heavy segment is swallowed by at most `B * Nat.log 2 (Fintype.card U)` leaf movable steps;
4. Every player's leaf movable steps preserve the exact multiplicity of each light segment.
-/

set_option autoImplicit false

open scoped BigOperators

@[expose] public section

namespace TruthMines.Results.ShapleyPoSLogLog

section Steps

/-- An oriented original equilibrium segment (either heavy or light). -/
inductive OrigStep (Heavy Light : Type*) where
  | heavy (h : Heavy) (rev : Bool)
  | light (l : Light) (rev : Bool)
  deriving DecidableEq

/-- An active step in a player's itinerary: either a heavy segment or a movable link
carrying the list of original segments it represents. -/
inductive ActiveStep (U Heavy Light : Type*) where
  | heavy (h : Heavy) (rev : Bool)
  | mov (u v : U) (orig : List (OrigStep Heavy Light))
  deriving DecidableEq

variable {U Heavy Light : Type*}

def OrigStep.src (hu hv : Heavy → U) (lu lv : Light → U) : OrigStep Heavy Light → U
  | .heavy h false => hu h
  | .heavy h true  => hv h
  | .light l false => lu l
  | .light l true  => lv l

def OrigStep.dst (hu hv : Heavy → U) (lu lv : Light → U) : OrigStep Heavy Light → U
  | .heavy h false => hv h
  | .heavy h true  => hu h
  | .light l false => lv l
  | .light l true  => lu l

def ActiveStep.src (hu hv : Heavy → U) : ActiveStep U Heavy Light → U
  | .heavy h false => hu h
  | .heavy h true  => hv h
  | .mov u _ _     => u

def ActiveStep.dst (hu hv : Heavy → U) : ActiveStep U Heavy Light → U
  | .heavy h false => hv h
  | .heavy h true  => hu h
  | .mov _ v _     => v

def ActiveStep.expand : ActiveStep U Heavy Light → List (OrigStep Heavy Light)
  | .heavy h rev => [.heavy h rev]
  | .mov _ _ orig => orig

def ActiveStep.isMov : ActiveStep U Heavy Light → Bool
  | .heavy _ _ => false
  | .mov _ _ _ => true

/-- A list of original steps forms a valid oriented chain from `a` to `b`. -/
def IsOrigChain (hu hv : Heavy → U) (lu lv : Light → U) :
    U → U → List (OrigStep Heavy Light) → Prop
  | a, b, [] => a = b
  | a, b, st :: rest =>
      st.src hu hv lu lv = a ∧ IsOrigChain hu hv lu lv (st.dst hu hv lu lv) b rest

lemma isOrigChain_append {hu hv : Heavy → U} {lu lv : Light → U}
    {a b c : U} {L₁ L₂ : List (OrigStep Heavy Light)}
    (h₁ : IsOrigChain hu hv lu lv a b L₁) (h₂ : IsOrigChain hu hv lu lv b c L₂) :
    IsOrigChain hu hv lu lv a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil =>
    cases h₁
    exact h₂
  | cons st rest ih =>
    exact ⟨h₁.1, ih h₁.2⟩

/-- A single active step is valid if any `.mov` step carries a valid `IsOrigChain` from `u` to `v`. -/
def ValidActiveStep (hu hv : Heavy → U) (lu lv : Light → U) :
    ActiveStep U Heavy Light → Prop
  | .heavy _ _ => True
  | .mov u v orig => IsOrigChain hu hv lu lv u v orig

/-- A list of active steps forms a valid chain from `a` to `b` whose vertices all lie in `W`. -/
def IsActiveChain (hu hv : Heavy → U) (lu lv : Light → U) (W : Finset U) :
    U → U → List (ActiveStep U Heavy Light) → Prop
  | a, b, [] => a = b ∧ a ∈ W
  | a, b, st :: rest =>
      a ∈ W ∧ st.src hu hv = a ∧ ValidActiveStep hu hv lu lv st ∧
      IsActiveChain hu hv lu lv W (st.dst hu hv) b rest

lemma isActiveChain_start_mem {hu hv : Heavy → U} {lu lv : Light → U} {W : Finset U}
    {a b : U} {L : List (ActiveStep U Heavy Light)}
    (h : IsActiveChain hu hv lu lv W a b L) : a ∈ W := by
  cases L with
  | nil => exact h.2
  | cons _ _ => exact h.1

lemma isActiveChain_end_mem {hu hv : Heavy → U} {lu lv : Light → U} {W : Finset U}
    {a b : U} {L : List (ActiveStep U Heavy Light)}
    (h : IsActiveChain hu hv lu lv W a b L) : b ∈ W := by
  induction L generalizing a with
  | nil => exact h.1 ▸ h.2
  | cons _ _ ih => exact ih h.2.2.2

lemma isActiveChain_step_mem {hu hv : Heavy → U} {lu lv : Light → U} {W : Finset U}
    {a b : U} {L : List (ActiveStep U Heavy Light)}
    (h : IsActiveChain hu hv lu lv W a b L) {st : ActiveStep U Heavy Light} (hst : st ∈ L) :
    st.src hu hv ∈ W ∧ st.dst hu hv ∈ W ∧ ValidActiveStep hu hv lu lv st := by
  induction L generalizing a with
  | nil => simp at hst
  | cons x rest ih =>
    rcases List.mem_cons.mp hst with rfl | hmem
    · exact ⟨h.2.1.symm ▸ h.1, isActiveChain_start_mem h.2.2.2, h.2.2.1⟩
    · exact ih h.2.2.2 hmem

lemma isActiveChain_expand {hu hv : Heavy → U} {lu lv : Light → U} {W : Finset U}
    {a b : U} {L : List (ActiveStep U Heavy Light)}
    (h : IsActiveChain hu hv lu lv W a b L) :
    IsOrigChain hu hv lu lv a b (L.flatMap ActiveStep.expand) := by
  induction L generalizing a with
  | nil => exact h.1
  | cons st rest ih =>
    simp only [List.flatMap_cons]
    have hst : IsOrigChain hu hv lu lv a (st.dst hu hv) st.expand := by
      cases st with
      | heavy h' rev =>
        cases rev <;> simpa [ActiveStep.expand, ActiveStep.src, ActiveStep.dst,
          OrigStep.src, OrigStep.dst, IsOrigChain] using h.2.1
      | mov u v orig =>
        have hsrc : u = a := h.2.1
        subst hsrc
        exact h.2.2.1
    exact isOrigChain_append hst (ih h.2.2.2)

/-- Predicate that an `OrigStep` uses heavy segment `h`. -/
def OrigStep.usesHeavy [DecidableEq Heavy] (h : Heavy) : OrigStep Heavy Light → Bool
  | .heavy h' _ => decide (h' = h)
  | .light _ _  => false

/-- Predicate that an `OrigStep` uses light segment `l`. -/
def OrigStep.usesLight [DecidableEq Light] (l : Light) : OrigStep Heavy Light → Bool
  | .heavy _ _  => false
  | .light l' _ => decide (l' = l)

/-- Number of `.mov` steps in `L` whose `orig` list contains heavy segment `h`. -/
def movHeavyCount [DecidableEq Heavy] (h : Heavy) :
    List (ActiveStep U Heavy Light) → ℕ
  | [] => 0
  | .heavy _ _ :: rest => movHeavyCount h rest
  | .mov _ _ orig :: rest =>
      (if orig.any (OrigStep.usesHeavy h) then 1 else 0) + movHeavyCount h rest

/-- Total multiplicity of light segment `l` across all `.mov` steps in `L`. -/
def movLightMultiplicity [DecidableEq Light] (l : Light) :
    List (ActiveStep U Heavy Light) → ℕ
  | [] => 0
  | .heavy _ _ :: rest => movLightMultiplicity l rest
  | .mov _ _ orig :: rest =>
      orig.countP (OrigStep.usesLight l) + movLightMultiplicity l rest

/-- Number of `.mov` steps in `L` crossing cut `A` (one endpoint in `A`, the other not in `A`). -/
def crossingMovCount [DecidableEq U] (hu hv : Heavy → U) (A : Finset U) :
    List (ActiveStep U Heavy Light) → ℕ
  | [] => 0
  | .heavy _ _ :: rest => crossingMovCount hu hv A rest
  | .mov u v _ :: rest =>
      (if (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) then 1 else 0) + crossingMovCount hu hv A rest

lemma movHeavyCount_append [DecidableEq Heavy] (h : Heavy)
    (L₁ L₂ : List (ActiveStep U Heavy Light)) :
    movHeavyCount h (L₁ ++ L₂) = movHeavyCount h L₁ + movHeavyCount h L₂ := by
  induction L₁ with
  | nil => simp [movHeavyCount]
  | cons st rest ih =>
    cases st <;> simp [movHeavyCount, ih, Nat.add_assoc]

lemma movLightMultiplicity_append [DecidableEq Light] (l : Light)
    (L₁ L₂ : List (ActiveStep U Heavy Light)) :
    movLightMultiplicity l (L₁ ++ L₂) = movLightMultiplicity l L₁ + movLightMultiplicity l L₂ := by
  induction L₁ with
  | nil => simp [movLightMultiplicity]
  | cons st rest ih =>
    cases st <;> simp [movLightMultiplicity, ih, Nat.add_assoc]

lemma crossingMovCount_append [DecidableEq U] (hu hv : Heavy → U) (A : Finset U)
    (L₁ L₂ : List (ActiveStep U Heavy Light)) :
    crossingMovCount hu hv A (L₁ ++ L₂) =
      crossingMovCount hu hv A L₁ + crossingMovCount hu hv A L₂ := by
  induction L₁ with
  | nil => simp [crossingMovCount]
  | cons st rest ih =>
    cases st <;> simp [crossingMovCount, ih, Nat.add_assoc]

lemma countP_flatMap_expand_light [DecidableEq Light] (l : Light)
    (L : List (ActiveStep U Heavy Light)) :
    (L.flatMap ActiveStep.expand).countP (OrigStep.usesLight l) =
      movLightMultiplicity l L := by
  induction L with
  | nil => simp [movLightMultiplicity]
  | cons st rest ih =>
    cases st with
    | heavy h rev =>
      simp [ActiveStep.expand, OrigStep.usesLight, movLightMultiplicity, ih]
    | mov u v orig =>
      simp [ActiveStep.expand, movLightMultiplicity, List.countP_append, ih]

lemma any_flatMap_expand_heavy_imp [DecidableEq Heavy] (h : Heavy)
    (L : List (ActiveStep U Heavy Light))
    (hany : (L.flatMap ActiveStep.expand).any (OrigStep.usesHeavy h) = true) :
    (∃ rev, ActiveStep.heavy h rev ∈ L) ∨ 0 < movHeavyCount h L := by
  induction L with
  | nil => simp at hany
  | cons st rest ih =>
    simp only [List.flatMap_cons, List.any_append, Bool.or_eq_true] at hany
    rcases hany with hst | hrest
    · cases st with
      | heavy h' rev =>
        simp [ActiveStep.expand, OrigStep.usesHeavy] at hst
        subst hst
        exact Or.inl ⟨rev, List.mem_cons_self⟩
      | mov u v orig =>
        right
        simp [ActiveStep.expand] at hst
        simp [movHeavyCount, hst]
    · rcases ih hrest with ⟨rev, hmem⟩ | hpos
      · exact Or.inl ⟨rev, List.mem_cons_of_mem _ hmem⟩
      · right
        cases st <;> simp [movHeavyCount] <;> omega

end Steps

section ExcursionSuppression

variable {U Heavy Light : Type*} [DecidableEq U] [DecidableEq Heavy] [DecidableEq Light]

/-- Given a chain `L` starting outside `T` and ending in `T`, split at the first step
whose destination lies in `T`. Returns `(prefixUpToReturn, remainderAfterReturn)`. -/
def splitUntilReturn (hu hv : Heavy → U) (T : Finset U) :
    List (ActiveStep U Heavy Light) →
      List (ActiveStep U Heavy Light) × List (ActiveStep U Heavy Light)
  | [] => ([], [])
  | st :: rest =>
      if st.dst hu hv ∈ T then ([st], rest)
      else
        let p := splitUntilReturn hu hv T rest
        (st :: p.1, p.2)

omit [DecidableEq Heavy] [DecidableEq Light] in
lemma splitUntilReturn_append (hu hv : Heavy → U) (T : Finset U)
    (L : List (ActiveStep U Heavy Light)) :
    (splitUntilReturn hu hv T L).1 ++ (splitUntilReturn hu hv T L).2 = L := by
  induction L with
  | nil => rfl
  | cons st rest ih =>
    unfold splitUntilReturn
    split_ifs
    · rfl
    · simp [ih]

omit [DecidableEq Heavy] [DecidableEq Light] in
lemma splitUntilReturn_spec {hu hv : Heavy → U} {lu lv : Light → U} {W T : Finset U}
    {a b : U} (ha : a ∉ T) (hb : b ∈ T) {L : List (ActiveStep U Heavy Light)}
    (hL : IsActiveChain hu hv lu lv W a b L) :
    ∃ t₂ ∈ T,
      IsActiveChain hu hv lu lv W a t₂ (splitUntilReturn hu hv T L).1 ∧
      IsActiveChain hu hv lu lv W t₂ b (splitUntilReturn hu hv T L).2 ∧
      (∀ st ∈ (splitUntilReturn hu hv T L).1, st.src hu hv ∉ T) ∧
      (∀ st ∈ (splitUntilReturn hu hv T L).1, st.dst hu hv ∉ T ∨
        st = (splitUntilReturn hu hv T L).1.getLast (by
          intro hnil
          have hlen := splitUntilReturn_append hu hv T L
          cases L with
          | nil => exact ha (hL.1 ▸ hb)
          | cons _ _ =>
            unfold splitUntilReturn at hnil
            split_ifs at hnil)) := by
  induction L generalizing a with
  | nil => exact absurd (hL.1 ▸ hb) ha
  | cons st rest ih =>
    unfold splitUntilReturn
    by_cases hdst : st.dst hu hv ∈ T
    · simp only [hdst, ↓reduceIte]
      refine ⟨st.dst hu hv, hdst, ?_, hL.2.2.2, ?_, ?_⟩
      · exact ⟨hL.1, hL.2.1, hL.2.2.1, rfl, isActiveChain_start_mem hL.2.2.2⟩
      · intro x hx
        rw [List.mem_singleton.mp hx, hL.2.1]
        exact ha
      · intro x hx
        right
        simp [List.mem_singleton.mp hx]
    · simp only [hdst, ↓reduceIte]
      obtain ⟨t₂, ht₂, hpre, hpost, hsrc, hdst_all⟩ := ih hdst hL.2.2.2
      refine ⟨t₂, ht₂, ⟨hL.1, hL.2.1, hL.2.2.1, hpre⟩, hpost, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hL.2.1.symm ▸ ha
        · exact hsrc x hmem
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Or.inl hdst
        · rcases hdst_all x hmem with hnot | hlast
          · exact Or.inl hnot
          · right
            have hne : (splitUntilReturn hu hv T rest).1 ≠ [] := by
              intro hnil
              cases rest with
              | nil => exact hdst (hL.2.2.2.1 ▸ hb)
              | cons _ _ =>
                unfold splitUntilReturn at hnil
                split_ifs at hnil
            rw [List.getLast_cons hne]
            exact hlast

/-- Suppress all excursions outside `T` in a chain starting and ending in `T`. -/
def suppressExcursions (hu hv : Heavy → U) (T : Finset U) :
    List (ActiveStep U Heavy Light) → List (ActiveStep U Heavy Light)
  | [] => []
  | st :: rest =>
      if st.dst hu hv ∈ T then
        st :: suppressExcursions hu hv T rest
      else
        let p := splitUntilReturn hu hv T rest
        let exc := st :: p.1
        let t₂ := match p.1.getLast? with
          | some last => last.dst hu hv
          | none => st.dst hu hv
        ActiveStep.mov (st.src hu hv) t₂ (exc.flatMap ActiveStep.expand) ::
          suppressExcursions hu hv T p.2
termination_by L => L.length
decreasing_by
  · simp
  · have h := splitUntilReturn_append hu hv T rest
    have hlen : (splitUntilReturn hu hv T rest).1.length +
        (splitUntilReturn hu hv T rest).2.length = rest.length := by
      rw [← List.length_append, h]
    simp only [List.length_cons]
    omega

omit [DecidableEq Heavy] [DecidableEq Light] in
lemma suppressExcursions_chain {hu hv : Heavy → U} {lu lv : Light → U} {W T : Finset U}
    {a b : U} (ha : a ∈ T) (hb : b ∈ T)
    {L : List (ActiveStep U Heavy Light)} (hL : IsActiveChain hu hv lu lv W a b L) :
    IsActiveChain hu hv lu lv T a b (suppressExcursions hu hv T L) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing a L with
  | h k ih =>
    cases L with
    | nil =>
      simp only [suppressExcursions]
      exact ⟨hL.1, ha⟩
    | cons st rest =>
      rw [suppressExcursions]
      by_cases hdst : st.dst hu hv ∈ T
      · simp only [hdst, ↓reduceIte]
        have hrest := ih rest.length (by simp [← hlen]) hdst hL.2.2.2 rfl
        exact ⟨ha, hL.2.1, hL.2.2.1, hrest⟩
      · simp only [hdst, ↓reduceIte]
        obtain ⟨t₂, ht₂, hpre, hpost, _, _⟩ := splitUntilReturn_spec hdst hb hL.2.2.2
        have hp1_ne : (splitUntilReturn hu hv T rest).1 ≠ [] := by
          intro hnil
          rw [hnil] at hpre
          exact hdst (hpre.1 ▸ ht₂)
        have hlast_dst : (match (splitUntilReturn hu hv T rest).1.getLast? with
            | some last => last.dst hu hv
            | none => st.dst hu hv) = t₂ := by
          have hget : ∀ {x y : U} {M : List (ActiveStep U Heavy Light)}
              (hne : M ≠ []) (hM : IsActiveChain hu hv lu lv W x y M),
              (match M.getLast? with | some last => last.dst hu hv | none => st.dst hu hv) = y := by
            intro x y M hne hM
            induction M generalizing x with
            | nil => exact absurd rfl hne
            | cons m ms ihm =>
              cases ms with
              | nil =>
                simp only [List.getLast?_singleton]
                exact hM.2.2.2.1
              | cons m2 ms2 =>
                have hne' : m2 :: ms2 ≠ [] := List.cons_ne_nil _ _
                have hgl : (m :: m2 :: ms2).getLast? = (m2 :: ms2).getLast? := rfl
                rw [hgl]
                exact ihm hne' hM.2.2.2
          exact hget hp1_ne hpre
        rw [hlast_dst]
        have hexc : IsActiveChain hu hv lu lv W a t₂ (st :: (splitUntilReturn hu hv T rest).1) :=
          ⟨hL.1, hL.2.1, hL.2.2.1, hpre⟩
        have hvalid : ValidActiveStep hu hv lu lv
            (ActiveStep.mov (st.src hu hv) t₂
              ((st :: (splitUntilReturn hu hv T rest).1).flatMap ActiveStep.expand)) := by
          simp only [ValidActiveStep, hL.2.1]
          exact isActiveChain_expand hexc
        have hlt : (splitUntilReturn hu hv T rest).2.length < k := by
          have happ := splitUntilReturn_append hu hv T rest
          have h1 : (splitUntilReturn hu hv T rest).1.length +
              (splitUntilReturn hu hv T rest).2.length = rest.length := by
            rw [← List.length_append, happ]
          have : k = rest.length + 1 := by simpa using hlen.symm
          omega
        have hpost_chain := ih _ hlt ht₂ hpost rfl
        exact ⟨ha, hL.2.1, hvalid, hpost_chain⟩

omit [DecidableEq Heavy] in
lemma suppressExcursions_light {hu hv : Heavy → U} (T : Finset U) (l : Light)
    (L : List (ActiveStep U Heavy Light)) :
    movLightMultiplicity l (suppressExcursions hu hv T L) = movLightMultiplicity l L := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h k ih =>
    cases L with
    | nil => simp [suppressExcursions, movLightMultiplicity]
    | cons st rest =>
      rw [suppressExcursions]
      by_cases hdst : st.dst hu hv ∈ T
      · simp only [hdst, ↓reduceIte]
        have hrec := ih rest.length (by simp [← hlen]) rest rfl
        cases st <;> simp [movLightMultiplicity, hrec]
      · simp only [hdst, ↓reduceIte]
        have happ := splitUntilReturn_append hu hv T rest
        have hlt : (splitUntilReturn hu hv T rest).2.length < k := by
          have h1 : (splitUntilReturn hu hv T rest).1.length +
              (splitUntilReturn hu hv T rest).2.length = rest.length := by
            rw [← List.length_append, happ]
          have : k = rest.length + 1 := by simpa using hlen.symm
          omega
        have hrec := ih _ hlt _ rfl
        simp only [movLightMultiplicity, countP_flatMap_expand_light, hrec]
        conv_rhs => rw [← happ]
        rw [← List.cons_append, movLightMultiplicity_append]

/-- Number of direct `.heavy h _` steps in an active itinerary. -/
def directHeavyCount (h : Heavy) : List (ActiveStep U Heavy Light) → ℕ
  | [] => 0
  | .heavy h' _ :: rest => (if h' = h then 1 else 0) + directHeavyCount h rest
  | .mov _ _ _ :: rest => directHeavyCount h rest

omit [DecidableEq U] [DecidableEq Light] in
lemma directHeavyCount_append (h : Heavy) (L₁ L₂ : List (ActiveStep U Heavy Light)) :
    directHeavyCount h (L₁ ++ L₂) = directHeavyCount h L₁ + directHeavyCount h L₂ := by
  induction L₁ with
  | nil => simp [directHeavyCount]
  | cons st rest ih =>
    cases st <;> simp [directHeavyCount, ih, Nat.add_assoc]

omit [DecidableEq Light] in
lemma suppressExcursions_directHeavy_le {hu hv : Heavy → U} (T : Finset U) (h : Heavy)
    (L : List (ActiveStep U Heavy Light)) :
    directHeavyCount h (suppressExcursions hu hv T L) ≤ directHeavyCount h L := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h k ih =>
    cases L with
    | nil => simp [suppressExcursions, directHeavyCount]
    | cons st rest =>
      rw [suppressExcursions]
      by_cases hdst : st.dst hu hv ∈ T
      · simp only [hdst, ↓reduceIte]
        have hrec := ih rest.length (by simp [← hlen]) rest rfl
        cases st <;> simp only [directHeavyCount] <;> omega
      · simp only [hdst, ↓reduceIte]
        have happ := splitUntilReturn_append hu hv T rest
        have hlt : (splitUntilReturn hu hv T rest).2.length < k := by
          have h1 : (splitUntilReturn hu hv T rest).1.length +
              (splitUntilReturn hu hv T rest).2.length = rest.length := by
            rw [← List.length_append, happ]
          have : k = rest.length + 1 := by simpa using hlen.symm
          omega
        have hrec := ih _ hlt _ rfl
        simp only [directHeavyCount]
        have hrhs : directHeavyCount h (st :: rest) =
            directHeavyCount h (st :: (splitUntilReturn hu hv T rest).1) +
            directHeavyCount h (splitUntilReturn hu hv T rest).2 := by
          conv_lhs => rw [← happ]
          rw [← List.cons_append, directHeavyCount_append]
        omega

omit [DecidableEq Light] in
lemma suppressExcursions_heavy_not_in_S {hu hv : Heavy → U} {lu lv : Light → U}
    {W S : Finset U} (_hSW : S ⊆ W)
    (hnoHeavyCross : ∀ h : Heavy, hu h ∈ W → hv h ∈ W →
      ¬ ((hu h ∈ S ∧ hv h ∉ S) ∨ (hv h ∈ S ∧ hu h ∉ S)))
    {h : Heavy} (hh : ¬ (hu h ∈ S ∧ hv h ∈ S))
    {a b : U} (ha : a ∈ W \ S) (hb : b ∈ W \ S)
    {L : List (ActiveStep U Heavy Light)} (hL : IsActiveChain hu hv lu lv W a b L) :
    movHeavyCount h (suppressExcursions hu hv (W \ S) L) ≤ movHeavyCount h L := by
  set T := W \ S
  induction hlen : L.length using Nat.strong_induction_on generalizing a L with
  | h k ih =>
    cases L with
    | nil => simp [suppressExcursions, movHeavyCount]
    | cons st rest =>
      rw [suppressExcursions]
      by_cases hdst : st.dst hu hv ∈ T
      · simp only [hdst, ↓reduceIte]
        have hrec := ih rest.length (by simp [← hlen]) hL.2.2.2 hdst rfl
        cases st <;> simp [movHeavyCount] <;> omega
      · simp only [hdst, ↓reduceIte]
        obtain ⟨t₂, ht₂, hpre, hpost, hsrc_notT, _⟩ := splitUntilReturn_spec hdst hb hL.2.2.2
        have happ := splitUntilReturn_append hu hv T rest
        have hlt : (splitUntilReturn hu hv T rest).2.length < k := by
          have h1 : (splitUntilReturn hu hv T rest).1.length +
              (splitUntilReturn hu hv T rest).2.length = rest.length := by
            rw [← List.length_append, happ]
          have : k = rest.length + 1 := by simpa using hlen.symm
          omega
        have hrec := ih _ hlt hpost ht₂ rfl
        have hexc_eq : st :: rest = (st :: (splitUntilReturn hu hv T rest).1) ++
            (splitUntilReturn hu hv T rest).2 := by
          simp [happ]
        rw [hexc_eq, movHeavyCount_append]
        simp only [movHeavyCount]
        have hbound : (if ((st :: (splitUntilReturn hu hv T rest).1).flatMap ActiveStep.expand).any
            (OrigStep.usesHeavy h) then 1 else 0) ≤
            movHeavyCount h (st :: (splitUntilReturn hu hv T rest).1) := by
          split_ifs with hany
          · rcases any_flatMap_expand_heavy_imp h _ hany with ⟨rev, hmem⟩ | hpos
            · exfalso
              have hexc_chain : IsActiveChain hu hv lu lv W a t₂
                  (st :: (splitUntilReturn hu hv T rest).1) :=
                ⟨hL.1, hL.2.1, hL.2.2.1, hpre⟩
              have hstep_mem := isActiveChain_step_mem hexc_chain hmem
              have hhuW : hu h ∈ W := by
                cases rev
                · exact hstep_mem.1
                · exact hstep_mem.2.1
              have hhvW : hv h ∈ W := by
                cases rev
                · exact hstep_mem.2.1
                · exact hstep_mem.1
              have hnc := hnoHeavyCross h hhuW hhvW
              rcases List.mem_cons.mp hmem with heq | hmem1
              · -- st = .heavy h rev, so st.src ∈ T and st.dst ∉ T, contradicting hnoHeavyCross!
                have hsrcT : st.src hu hv ∈ T := hL.2.1.symm ▸ ha
                have hsrc_notS : st.src hu hv ∉ S := (Finset.mem_sdiff.mp hsrcT).2
                have hdst_inS : st.dst hu hv ∈ S := by
                  by_contra hnotS
                  exact hdst (Finset.mem_sdiff.mpr ⟨isActiveChain_start_mem hL.2.2.2, hnotS⟩)
                rw [← heq] at hsrc_notS hdst_inS
                cases rev <;> simp [ActiveStep.src, ActiveStep.dst] at hsrc_notS hdst_inS
                · exact hnc (Or.inr ⟨hdst_inS, hsrc_notS⟩)
                · exact hnc (Or.inl ⟨hdst_inS, hsrc_notS⟩)
              · -- .heavy h rev ∈ p.1, so its src ∉ T (hence ∈ S); by hnoHeavyCross both endpoints ∈ S!
                have hsrc_notT' : (ActiveStep.heavy h rev : ActiveStep U Heavy Light).src hu hv ∉ T :=
                  hsrc_notT _ hmem1
                have hsrc_inS : (ActiveStep.heavy h rev : ActiveStep U Heavy Light).src hu hv ∈ S := by
                  by_contra hnotS
                  exact hsrc_notT' (Finset.mem_sdiff.mpr ⟨hstep_mem.1, hnotS⟩)
                cases rev <;> simp [ActiveStep.src] at hsrc_inS
                · have hhvS : hv h ∈ S := by
                    by_contra hnotS; exact hnc (Or.inl ⟨hsrc_inS, hnotS⟩)
                  exact hh ⟨hsrc_inS, hhvS⟩
                · have hhuS : hu h ∈ S := by
                    by_contra hnotS; exact hnc (Or.inr ⟨hsrc_inS, hnotS⟩)
                  exact hh ⟨hhuS, hsrc_inS⟩
            · exact hpos
          · exact Nat.zero_le _
        omega

omit [DecidableEq Light] in
lemma suppressExcursions_heavy_in_S {hu hv : Heavy → U} {lu lv : Light → U}
    {W S : Finset U}
    (hnoHeavyCross : ∀ h : Heavy, hu h ∈ W → hv h ∈ W →
      ¬ ((hu h ∈ S ∧ hv h ∉ S) ∨ (hv h ∈ S ∧ hu h ∉ S)))
    (h : Heavy) {a b : U} (ha : a ∈ W \ S) (hb : b ∈ W \ S)
    {L : List (ActiveStep U Heavy Light)} (hL : IsActiveChain hu hv lu lv W a b L) :
    movHeavyCount h (suppressExcursions hu hv (W \ S) L) ≤
      movHeavyCount h L + crossingMovCount hu hv S L := by
  set T := W \ S
  induction hlen : L.length using Nat.strong_induction_on generalizing a L with
  | h k ih =>
    cases L with
    | nil => simp [suppressExcursions, movHeavyCount, crossingMovCount]
    | cons st rest =>
      rw [suppressExcursions]
      by_cases hdst : st.dst hu hv ∈ T
      · simp only [hdst, ↓reduceIte]
        have hrec := ih rest.length (by simp [← hlen]) hL.2.2.2 hdst rfl
        cases st <;> simp [movHeavyCount, crossingMovCount] <;> omega
      · simp only [hdst, ↓reduceIte]
        obtain ⟨t₂, ht₂, _, hpost, _, _⟩ := splitUntilReturn_spec hdst hb hL.2.2.2
        have happ := splitUntilReturn_append hu hv T rest
        have hlt : (splitUntilReturn hu hv T rest).2.length < k := by
          have h1 : (splitUntilReturn hu hv T rest).1.length +
              (splitUntilReturn hu hv T rest).2.length = rest.length := by
            rw [← List.length_append, happ]
          have : k = rest.length + 1 := by simpa using hlen.symm
          omega
        have hrec := ih _ hlt hpost ht₂ rfl
        -- st crosses (S, T), so st MUST be a crossing .mov step!
        have hst_notS : st.src hu hv ∉ S := (Finset.mem_sdiff.mp (hL.2.1.symm ▸ ha)).2
        have hst_inS : st.dst hu hv ∈ S := by
          by_contra hnotS
          exact hdst (Finset.mem_sdiff.mpr ⟨isActiveChain_start_mem hL.2.2.2, hnotS⟩)
        have hst_cross : 1 ≤ crossingMovCount hu hv S [st] := by
          cases st with
          | heavy h' rev =>
            exfalso
            have hstep := isActiveChain_step_mem hL List.mem_cons_self
            have hhuW : hu h' ∈ W := by
              cases rev
              · exact hstep.1
              · exact hstep.2.1
            have hhvW : hv h' ∈ W := by
              cases rev
              · exact hstep.2.1
              · exact hstep.1
            have hnc := hnoHeavyCross h' hhuW hhvW
            cases rev <;> simp [ActiveStep.src, ActiveStep.dst] at hst_notS hst_inS
            · exact hnc (Or.inr ⟨hst_inS, hst_notS⟩)
            · exact hnc (Or.inl ⟨hst_inS, hst_notS⟩)
          | mov u v orig =>
            simp only [ActiveStep.src, ActiveStep.dst] at hst_notS hst_inS
            simp [crossingMovCount, hst_inS, hst_notS]
        have hexc_eq : st :: rest = [st] ++ (splitUntilReturn hu hv T rest).1 ++
            (splitUntilReturn hu hv T rest).2 := by
          simp [happ]
        rw [hexc_eq, movHeavyCount_append, movHeavyCount_append,
          crossingMovCount_append, crossingMovCount_append]
        simp only [movHeavyCount]
        have h1 : (if ((st :: (splitUntilReturn hu hv T rest).1).flatMap ActiveStep.expand).any
            (OrigStep.usesHeavy h) then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega

end ExcursionSuppression

section Decomposition

variable {U Player Heavy Light Opt : Type*}
  [Fintype U] [DecidableEq U]
  [Fintype Player] [DecidableEq Player]
  [Fintype Heavy] [DecidableEq Heavy]
  [Fintype Light] [DecidableEq Light]
  [Fintype Opt] [DecidableEq Opt]

/-- A leaf region of the sparse-cut decomposition. -/
structure LeafRegion (U Player Heavy Light : Type*) where
  verts : Finset U
  players : Finset Player
  itin : Player → List (ActiveStep U Heavy Light)

/-- Fixed-link cut weight inside a region `W` across a cut `A`: counts heavy segments and OPT
links with both endpoints in `W` that cross `A`. -/
noncomputable def regionFixedCut (hu hv : Heavy → U) (ou ov : Opt → U) (W A : Finset U) : ℕ :=
  (Finset.univ.filter fun h : Heavy ↦
    hu h ∈ W ∧ hv h ∈ W ∧ sym2Crosses A s(hu h, hv h)).card +
  (Finset.univ.filter fun o : Opt ↦
    ou o ∈ W ∧ ov o ∈ W ∧ sym2Crosses A s(ou o, ov o)).card

/-- Total number of movable steps of active players `P` crossing cut `A`. -/
def activeMovCut (hu hv : Heavy → U) (P : Finset Player)
    (itin : Player → List (ActiveStep U Heavy Light)) (A : Finset U) : ℕ :=
  ∑ i ∈ P, crossingMovCount hu hv A (itin i)

omit [Fintype U] [Fintype Heavy] [DecidableEq Heavy] [Fintype Light] [DecidableEq Light] in
lemma crossingMovCount_sdiff {hu hv : Heavy → U} {lu lv : Light → U} {W A : Finset U}
    (_hAW : A ⊆ W) {a b : U} {L : List (ActiveStep U Heavy Light)}
    (hL : IsActiveChain hu hv lu lv W a b L) :
    crossingMovCount hu hv (W \ A) L = crossingMovCount hu hv A L := by
  induction L generalizing a with
  | nil => simp [crossingMovCount]
  | cons st rest ih =>
    have hrec := ih hL.2.2.2
    cases st with
    | heavy h rev => simp [crossingMovCount, hrec]
    | mov u v orig =>
      have hmem := isActiveChain_step_mem hL List.mem_cons_self
      have huW : u ∈ W := hmem.1
      have hvW : v ∈ W := hmem.2.1
      have hiff : ((u ∈ W \ A ∧ v ∉ W \ A) ∨ (v ∈ W \ A ∧ u ∉ W \ A)) ↔
          ((u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) := by
        simp only [Finset.mem_sdiff, huW, hvW, true_and, not_not]
        tauto
      simp only [crossingMovCount, hiff, hrec]

omit [Fintype U] in
lemma sym2Crosses_sdiff_iff {W A : Finset U} (_hAW : A ⊆ W) {x y : U} (hx : x ∈ W) (hy : y ∈ W) :
    sym2Crosses (W \ A) s(x, y) ↔ sym2Crosses A s(x, y) := by
  simp only [sym2Crosses_mk, Finset.mem_sdiff, hx, hy, true_and, not_not]
  tauto

omit [Fintype U] [DecidableEq Heavy] [DecidableEq Opt] in
lemma regionFixedCut_sdiff (hu hv : Heavy → U) (ou ov : Opt → U) {W A : Finset U} (hAW : A ⊆ W) :
    regionFixedCut hu hv ou ov W (W \ A) = regionFixedCut hu hv ou ov W A := by
  unfold regionFixedCut
  congr 1
  · congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (sym2Crosses_sdiff_iff hAW h1 h2).mp h3⟩,
           fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (sym2Crosses_sdiff_iff hAW h1 h2).mpr h3⟩⟩
  · congr 1; ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (sym2Crosses_sdiff_iff hAW h1 h2).mp h3⟩,
           fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, (sym2Crosses_sdiff_iff hAW h1 h2).mpr h3⟩⟩

/-- An OPT chain from `a` to `b` inside `W`. -/
def IsOptChain (ou ov : Opt → U) (W : Finset U) : U → U → List (Opt × Bool) → Prop
  | a, b, [] => a = b ∧ a ∈ W
  | a, b, (o, rev) :: rest =>
      a ∈ W ∧ (if rev then ov o else ou o) = a ∧
      IsOptChain ou ov W (if rev then ou o else ov o) b rest

omit [Fintype U] [Fintype Opt] [DecidableEq Opt] in
lemma isOptChain_same_side {ou ov : Opt → U} {W S : Finset U}
    (hnoOptCross : ∀ o : Opt, ou o ∈ W → ov o ∈ W → ¬ sym2Crosses S s(ou o, ov o))
    {a b : U} {L : List (Opt × Bool)} (hL : IsOptChain ou ov W a b L) :
    (a ∈ S → b ∈ S ∧ IsOptChain ou ov S a b L) ∧
    (a ∉ S → b ∉ S ∧ IsOptChain ou ov (W \ S) a b L) := by
  induction L generalizing a with
  | nil =>
    constructor
    · intro ha; exact ⟨hL.1 ▸ ha, hL.1, ha⟩
    · intro ha; exact ⟨hL.1 ▸ ha, hL.1, Finset.mem_sdiff.mpr ⟨hL.2, ha⟩⟩
  | cons st rest ih =>
    rcases st with ⟨o, rev⟩
    have hdstW : (if rev then ou o else ov o) ∈ W := by
      cases rest with
      | nil => exact hL.2.2.2
      | cons _ _ => exact hL.2.2.1
    have houW : ou o ∈ W := by
      cases rev
      · have hsrc : ou o = a := hL.2.1
        exact hsrc ▸ hL.1
      · simpa using hdstW
    have hovW : ov o ∈ W := by
      cases rev
      · simpa using hdstW
      · have hsrc : ov o = a := hL.2.1
        exact hsrc ▸ hL.1
    have hnc := hnoOptCross o houW hovW
    simp only [sym2Crosses_mk, not_or, not_and, not_not] at hnc
    have hiff : (if rev then ov o else ou o) ∈ S ↔ (if rev then ou o else ov o) ∈ S := by
      cases rev <;> simp <;> constructor <;> intro h <;> tauto
    rw [hL.2.1] at hiff
    constructor
    · intro ha
      have hnextS : (if rev then ou o else ov o) ∈ S := hiff.mp ha
      obtain ⟨hbS, hrestS⟩ := (ih hL.2.2).1 hnextS
      exact ⟨hbS, ha, hL.2.1, hrestS⟩
    · intro ha
      have hnextNotS : (if rev then ou o else ov o) ∉ S := fun h ↦ ha (hiff.mpr h)
      obtain ⟨hbNotS, hrestT⟩ := (ih hL.2.2).2 hnextNotS
      exact ⟨hbNotS, Finset.mem_sdiff.mpr ⟨hL.1, ha⟩, hL.2.1, hrestT⟩

omit [Fintype U] [Fintype Heavy] [DecidableEq Heavy] [Fintype Light] [DecidableEq Light] in
lemma isOptChain_stay_in_side {hu hv : Heavy → U} {lu lv : Light → U}
    {W S : Finset U} {a b : U} {L : List (ActiveStep U Heavy Light)}
    (hL : IsActiveChain hu hv lu lv W a b L)
    (hnoHeavyCross : ∀ h : Heavy, hu h ∈ W → hv h ∈ W → ¬ sym2Crosses S s(hu h, hv h))
    (hnoMovCross : crossingMovCount hu hv S L = 0) :
    (a ∈ S → IsActiveChain hu hv lu lv S a b L) ∧
    (a ∉ S → IsActiveChain hu hv lu lv (W \ S) a b L) := by
  induction L generalizing a with
  | nil =>
    constructor
    · intro ha; exact ⟨hL.1, ha⟩
    · intro ha; exact ⟨hL.1, Finset.mem_sdiff.mpr ⟨hL.2, ha⟩⟩
  | cons st rest ih =>
    have hdstW : st.dst hu hv ∈ W := isActiveChain_start_mem hL.2.2.2
    have hrestZero : crossingMovCount hu hv S rest = 0 := by
      cases st <;> simp [crossingMovCount] at hnoMovCross <;> omega
    have hiff : a ∈ S ↔ st.dst hu hv ∈ S := by
      cases st with
      | heavy h rev =>
        have hstep := isActiveChain_step_mem hL List.mem_cons_self
        have hhuW : hu h ∈ W := by
          cases rev
          · exact hstep.1
          · exact hstep.2.1
        have hhvW : hv h ∈ W := by
          cases rev
          · exact hstep.2.1
          · exact hstep.1
        have hnc := hnoHeavyCross h hhuW hhvW
        simp only [sym2Crosses_mk, not_or, not_and, not_not] at hnc
        have hsrc : (ActiveStep.heavy h rev : ActiveStep U Heavy Light).src hu hv = a := hL.2.1
        cases rev <;> simp [ActiveStep.src, ActiveStep.dst] at hsrc ⊢ <;> subst hsrc <;> tauto
      | mov u v orig =>
        have hsrc : u = a := hL.2.1
        subst hsrc
        simp only [crossingMovCount, Nat.add_eq_zero_iff] at hnoMovCross
        have h0 : ¬ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
          intro hc; simp [hc] at hnoMovCross
        simp only [ActiveStep.dst]
        tauto
    constructor
    · intro ha
      exact ⟨ha, hL.2.1, hL.2.2.1, (ih hL.2.2.2 hrestZero).1 (hiff.mp ha)⟩
    · intro ha
      exact ⟨Finset.mem_sdiff.mpr ⟨hL.1, ha⟩, hL.2.1, hL.2.2.1,
        (ih hL.2.2.2 hrestZero).2 (fun h ↦ ha (hiff.mpr h))⟩

lemma nat_log2_succ_le_of_two_mul_le {s w : ℕ} (hs : 1 ≤ s) (h2 : 2 * s ≤ w) :
    Nat.log 2 s + 1 ≤ Nat.log 2 w := by
  have h1 : 2 ^ (Nat.log 2 s + 1) ≤ w := by
    calc 2 ^ (Nat.log 2 s + 1) = 2 * 2 ^ (Nat.log 2 s) := by ring
      _ ≤ 2 * s := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      _ ≤ w := h2
  exact Nat.le_log_of_pow_le (by omega) h1

/-- Output bundle of the sparse-cut decomposition on a region `W`. -/
structure SparseCutOutput (U Player Heavy Light Opt : Type*)
    [Fintype U] [DecidableEq U]
    [Fintype Player] [DecidableEq Player]
    [Fintype Heavy] [DecidableEq Heavy]
    [Fintype Light] [DecidableEq Light]
    [Fintype Opt] [DecidableEq Opt]
    (hu hv : Heavy → U) (lu lv : Light → U) (ou ov : Opt → U)
    (src dst : Player → U) (optPath : Player → List (Opt × Bool))
    (W : Finset U) (P_W : Finset Player)
    (initItin : Player → List (ActiveStep U Heavy Light)) (B : ℕ) where
  leaves : List (LeafRegion U Player Heavy Light)
  dropped : Finset Player
  dropped_sub : dropped ⊆ P_W
  leaves_nonempty : ∀ ℓ ∈ leaves, ℓ.verts.Nonempty
  leaves_sub : ∀ ℓ ∈ leaves, ℓ.verts ⊆ W
  leaves_disj : leaves.Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint ℓ₁.verts ℓ₂.verts)
  leaves_cover : ∀ u ∈ W, ∃ ℓ ∈ leaves, u ∈ ℓ.verts
  leaves_players_sub : ∀ ℓ ∈ leaves, ℓ.players ⊆ P_W
  leaves_players_disj : leaves.Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint ℓ₁.players ℓ₂.players)
  leaves_players_disj_dropped : ∀ ℓ ∈ leaves, Disjoint ℓ.players dropped
  players_cover : ∀ i ∈ P_W, i ∈ dropped ∨ ∃ ℓ ∈ leaves, i ∈ ℓ.players
  leaf_chain : ∀ ℓ ∈ leaves, ∀ i ∈ ℓ.players,
    IsActiveChain hu hv lu lv ℓ.verts (src i) (dst i) (ℓ.itin i)
  leaf_min_cut : ∀ ℓ ∈ leaves, ∀ A : Finset U,
    A ⊆ ℓ.verts → A.Nonempty → A ≠ ℓ.verts →
    B ≤ B * regionFixedCut hu hv ou ov ℓ.verts A +
        activeMovCut hu hv ℓ.players ℓ.itin A
  dropped_opt_bound : ∀ o : Opt,
    (dropped.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i).card ≤
      if ou o ∈ W ∧ ov o ∈ W then B * Nat.log 2 W.card else 0
  heavy_swallow_bound : ∀ h : Heavy,
    (leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, movHeavyCount h (ℓ.itin i)).sum ≤
      (∑ i ∈ P_W, movHeavyCount h (initItin i)) +
        if hu h ∈ W ∧ hv h ∈ W then B * Nat.log 2 W.card else 0
  light_preserve : ∀ ℓ ∈ leaves, ∀ i ∈ ℓ.players, ∀ l : Light,
    movLightMultiplicity l (ℓ.itin i) = movLightMultiplicity l (initItin i)
  direct_heavy_le : ∀ ℓ ∈ leaves, ∀ i ∈ ℓ.players, ∀ h : Heavy,
    directHeavyCount h (ℓ.itin i) ≤ directHeavyCount h (initItin i)

/-- Recursive existence of the sparse-cut decomposition on any nonempty region `W`. -/
theorem exists_sparseCutOutput
    (hu hv : Heavy → U) (lu lv : Light → U) (ou ov : Opt → U)
    (src dst : Player → U) (optPath : Player → List (Opt × Bool))
    (B : ℕ)
    (W : Finset U) (hW : W.Nonempty)
    (P_W : Finset Player)
    (initItin : Player → List (ActiveStep U Heavy Light))
    (hinit : ∀ i ∈ P_W, IsActiveChain hu hv lu lv W (src i) (dst i) (initItin i))
    (hopt : ∀ i ∈ P_W, IsOptChain ou ov W (src i) (dst i) (optPath i)) :
    Nonempty (SparseCutOutput U Player Heavy Light Opt hu hv lu lv ou ov src dst optPath
      W P_W initItin B) := by
  induction hcard : W.card using Nat.strong_induction_on generalizing W P_W initItin with
  | h k ih =>
    by_cases hsparse : ∃ S : Finset U,
        S ⊆ W ∧ S.Nonempty ∧ S ≠ W ∧ 2 * S.card ≤ W.card ∧
        regionFixedCut hu hv ou ov W S = 0 ∧
        activeMovCut hu hv P_W initItin S < B
    · rcases hsparse with ⟨S, hSW, hSne, hSneW, h2S, hfix0, hmovLt⟩
      set T : Finset U := W \ S
      have hTW : T ⊆ W := Finset.sdiff_subset
      have hTne : T.Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hSneW (Finset.Subset.antisymm hSW h))
      have hdisjST : Disjoint S T := Finset.disjoint_sdiff
      have hS_lt : S.card < k := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSW, hSneW⟩)
        omega
      have hT_lt : T.card < k := by
        have : T.card = W.card - S.card := Finset.card_sdiff_of_subset hSW
        have : 1 ≤ S.card := hSne.card_pos
        omega
      have hnoHeavyCross : ∀ h : Heavy, hu h ∈ W → hv h ∈ W → ¬ sym2Crosses S s(hu h, hv h) := by
        intro h h1 h2 hc
        have hpos : 0 < regionFixedCut hu hv ou ov W S := by
          unfold regionFixedCut
          have : 0 < (Finset.univ.filter fun h' : Heavy ↦
              hu h' ∈ W ∧ hv h' ∈ W ∧ sym2Crosses S s(hu h', hv h')).card :=
            Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, h1, h2, hc⟩⟩
          omega
        omega
      have hnoOptCross : ∀ o : Opt, ou o ∈ W → ov o ∈ W → ¬ sym2Crosses S s(ou o, ov o) := by
        intro o h1 h2 hc
        have hpos : 0 < regionFixedCut hu hv ou ov W S := by
          unfold regionFixedCut
          have : 0 < (Finset.univ.filter fun o' : Opt ↦
              ou o' ∈ W ∧ ov o' ∈ W ∧ sym2Crosses S s(ou o', ov o')).card :=
            Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ o, h1, h2, hc⟩⟩
          omega
        omega
      -- Partition players P_W into P_S (S-based, non-crossing), D_S (S-based, crossing -> dropped),
      -- and P_T (T-based, excursions suppressed)
      let P_S : Finset Player := P_W.filter fun i ↦ src i ∈ S ∧ crossingMovCount hu hv S (initItin i) = 0
      let D_S : Finset Player := P_W.filter fun i ↦ src i ∈ S ∧ 0 < crossingMovCount hu hv S (initItin i)
      let P_T : Finset Player := P_W.filter fun i ↦ src i ∉ S
      let itin_T : Player → List (ActiveStep U Heavy Light) := fun i ↦
        if crossingMovCount hu hv S (initItin i) = 0 then initItin i
        else suppressExcursions hu hv T (initItin i)
      -- Verify chains & OPT chains on S and T
      have hinit_S : ∀ i ∈ P_S, IsActiveChain hu hv lu lv S (src i) (dst i) (initItin i) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiW, hsrcS, hzero⟩
        exact (isOptChain_stay_in_side (hinit i hiW) hnoHeavyCross hzero).1 hsrcS
      have hopt_S : ∀ i ∈ P_S, IsOptChain ou ov S (src i) (dst i) (optPath i) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiW, hsrcS, _⟩
        exact ((isOptChain_same_side hnoOptCross (hopt i hiW)).1 hsrcS).2
      have hinit_T : ∀ i ∈ P_T, IsActiveChain hu hv lu lv T (src i) (dst i) (itin_T i) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiW, hsrcNotS⟩
        have hsrcT : src i ∈ T := Finset.mem_sdiff.mpr ⟨isActiveChain_start_mem (hinit i hiW), hsrcNotS⟩
        have hdstNotS : dst i ∉ S := ((isOptChain_same_side hnoOptCross (hopt i hiW)).2 hsrcNotS).1
        have hdstT : dst i ∈ T := Finset.mem_sdiff.mpr ⟨isActiveChain_end_mem (hinit i hiW), hdstNotS⟩
        simp only [itin_T]
        split_ifs with hzero
        · exact (isOptChain_stay_in_side (hinit i hiW) hnoHeavyCross hzero).2 hsrcNotS
        · exact suppressExcursions_chain hsrcT hdstT (hinit i hiW)
      have hopt_T : ∀ i ∈ P_T, IsOptChain ou ov T (src i) (dst i) (optPath i) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiW, hsrcNotS⟩
        exact ((isOptChain_same_side hnoOptCross (hopt i hiW)).2 hsrcNotS).2
      -- Recurse on S and T
      obtain ⟨outS⟩ := ih S.card hS_lt S hSne P_S initItin hinit_S hopt_S rfl
      obtain ⟨outT⟩ := ih T.card hT_lt T hTne P_T itin_T hinit_T hopt_T rfl
      -- Disjointness of P_S, D_S, P_T
      have hdisj_PS_PT : Disjoint P_S P_T := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
      have hdisj_PS_DS : Disjoint P_S D_S := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2.2
        omega
      have hdisj_PT_DS : Disjoint P_T D_S := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
      -- Bound |D_S| < B (actually ≤ activeMovCut < B)
      have hDS_card : D_S.card ≤ ∑ i ∈ D_S, crossingMovCount hu hv S (initItin i) := by
        calc D_S.card = ∑ _i ∈ D_S, 1 := by simp
          _ ≤ ∑ i ∈ D_S, crossingMovCount hu hv S (initItin i) :=
              Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.2
      have hDS_lt_B : D_S.card < B := by
        have hsub : D_S ⊆ P_W := Finset.filter_subset _ _
        have hle : ∑ i ∈ D_S, crossingMovCount hu hv S (initItin i) ≤
            activeMovCut hu hv P_W initItin S :=
          Finset.sum_le_sum_of_subset hsub
        omega
      have hlogS : Nat.log 2 S.card + 1 ≤ Nat.log 2 W.card :=
        nat_log2_succ_le_of_two_mul_le hSne.card_pos h2S
      have hlogT : Nat.log 2 T.card ≤ Nat.log 2 W.card :=
        Nat.log_mono_right (Finset.card_le_card hTW)
      refine ⟨{
        leaves := outS.leaves ++ outT.leaves
        dropped := D_S ∪ outS.dropped ∪ outT.dropped
        dropped_sub := by
          intro i hi
          simp only [Finset.mem_union] at hi
          rcases hi with (h1 | h2) | h3
          · exact Finset.filter_subset _ _ h1
          · exact Finset.filter_subset _ _ (outS.dropped_sub h2)
          · exact Finset.filter_subset _ _ (outT.dropped_sub h3)
        leaves_nonempty := by
          intro ℓ hℓ
          rcases List.mem_append.mp hℓ with h1 | h2
          · exact outS.leaves_nonempty ℓ h1
          · exact outT.leaves_nonempty ℓ h2
        leaves_sub := by
          intro ℓ hℓ
          rcases List.mem_append.mp hℓ with h1 | h2
          · exact (outS.leaves_sub ℓ h1).trans hSW
          · exact (outT.leaves_sub ℓ h2).trans hTW
        leaves_disj := by
          rw [List.pairwise_append]
          refine ⟨outS.leaves_disj, outT.leaves_disj, fun ℓ₁ h1 ℓ₂ h2 ↦ ?_⟩
          exact Disjoint.mono (outS.leaves_sub ℓ₁ h1) (outT.leaves_sub ℓ₂ h2) hdisjST
        leaves_cover := by
          intro u huW
          by_cases huS : u ∈ S
          · obtain ⟨ℓ, hℓ, hu⟩ := outS.leaves_cover u huS
            exact ⟨ℓ, List.mem_append_left _ hℓ, hu⟩
          · obtain ⟨ℓ, hℓ, hu⟩ := outT.leaves_cover u (Finset.mem_sdiff.mpr ⟨huW, huS⟩)
            exact ⟨ℓ, List.mem_append_right _ hℓ, hu⟩
        leaves_players_sub := by
          intro ℓ hℓ
          rcases List.mem_append.mp hℓ with h1 | h2
          · exact (outS.leaves_players_sub ℓ h1).trans (Finset.filter_subset _ _)
          · exact (outT.leaves_players_sub ℓ h2).trans (Finset.filter_subset _ _)
        leaves_players_disj := by
          rw [List.pairwise_append]
          refine ⟨outS.leaves_players_disj, outT.leaves_players_disj, fun ℓ₁ h1 ℓ₂ h2 ↦ ?_⟩
          exact Disjoint.mono (outS.leaves_players_sub ℓ₁ h1) (outT.leaves_players_sub ℓ₂ h2) hdisj_PS_PT
        leaves_players_disj_dropped := by
          intro ℓ hℓ
          rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
          rcases List.mem_append.mp hℓ with h1 | h2
          · refine ⟨⟨Disjoint.mono_left (outS.leaves_players_sub ℓ h1) hdisj_PS_DS,
              outS.leaves_players_disj_dropped ℓ h1⟩,
              Disjoint.mono (outS.leaves_players_sub ℓ h1) outT.dropped_sub hdisj_PS_PT⟩
          · refine ⟨⟨Disjoint.mono_left (outT.leaves_players_sub ℓ h2) hdisj_PT_DS,
              Disjoint.mono (outT.leaves_players_sub ℓ h2) outS.dropped_sub hdisj_PS_PT.symm⟩,
              outT.leaves_players_disj_dropped ℓ h2⟩
        players_cover := by
          intro i hiW
          by_cases hsrcS : src i ∈ S
          · by_cases hzero : crossingMovCount hu hv S (initItin i) = 0
            · have hiS : i ∈ P_S := Finset.mem_filter.mpr ⟨hiW, hsrcS, hzero⟩
              rcases outS.players_cover i hiS with hd | ⟨ℓ, hℓ, hiℓ⟩
              · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ hd))
              · exact Or.inr ⟨ℓ, List.mem_append_left _ hℓ, hiℓ⟩
            · have hiD : i ∈ D_S := Finset.mem_filter.mpr ⟨hiW, hsrcS, Nat.pos_of_ne_zero hzero⟩
              exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hiD))
          · have hiT : i ∈ P_T := Finset.mem_filter.mpr ⟨hiW, hsrcS⟩
            rcases outT.players_cover i hiT with hd | ⟨ℓ, hℓ, hiℓ⟩
            · exact Or.inl (Finset.mem_union_right _ hd)
            · exact Or.inr ⟨ℓ, List.mem_append_right _ hℓ, hiℓ⟩
        leaf_chain := by
          intro ℓ hℓ i hi
          rcases List.mem_append.mp hℓ with h1 | h2
          · exact outS.leaf_chain ℓ h1 i hi
          · exact outT.leaf_chain ℓ h2 i hi
        leaf_min_cut := by
          intro ℓ hℓ A hA hAne hAne'
          rcases List.mem_append.mp hℓ with h1 | h2
          · exact outS.leaf_min_cut ℓ h1 A hA hAne hAne'
          · exact outT.leaf_min_cut ℓ h2 A hA hAne hAne'
        dropped_opt_bound := by
          intro o
          have hcard_union :
              ((D_S ∪ outS.dropped ∪ outT.dropped).filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i).card ≤
              (D_S.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i).card +
              (outS.dropped.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i).card +
              (outT.dropped.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i).card := by
            rw [Finset.filter_union, Finset.filter_union]
            have h1 := Finset.card_union_le
              ((D_S.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i) ∪
               (outS.dropped.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i))
              (outT.dropped.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i)
            have h2 := Finset.card_union_le
              (D_S.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i)
              (outS.dropped.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i)
            omega
          have hDS_zero_of_notS : ¬ (ou o ∈ S ∧ ov o ∈ S) →
              (D_S.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i).card = 0 := by
            intro hnotS
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hiD ⟨rev, hmem⟩
            rcases Finset.mem_filter.mp hiD with ⟨hiW, hsrcS, _⟩
            have hoptS : IsOptChain ou ov S (src i) (dst i) (optPath i) :=
              ((isOptChain_same_side hnoOptCross (hopt i hiW)).1 hsrcS).2
            have hends : ∀ {a b : U} {L : List (Opt × Bool)},
                IsOptChain ou ov S a b L → (o, rev) ∈ L → ou o ∈ S ∧ ov o ∈ S := by
              intro a b L hL hm
              induction L generalizing a with
              | nil => simp at hm
              | cons x xs ihx =>
                rcases List.mem_cons.mp hm with rfl | hm'
                · have hnext : (if rev then ou o else ov o) ∈ S := by
                    cases xs with
                    | nil => exact hL.2.2.2
                    | cons _ _ => exact hL.2.2.1
                  cases rev
                  · have hsrc : ou o = a := hL.2.1
                    exact ⟨hsrc ▸ hL.1, by simpa using hnext⟩
                  · have hsrc : ov o = a := hL.2.1
                    exact ⟨by simpa using hnext, hsrc ▸ hL.1⟩
                · exact ihx hL.2.2 hm'
            exact hnotS (hends hoptS hmem)
          have hS_bd := outS.dropped_opt_bound o
          have hT_bd := outT.dropped_opt_bound o
          by_cases hoW : ou o ∈ W ∧ ov o ∈ W
          · by_cases hoS : ou o ∈ S ∧ ov o ∈ S
            · have hoNotT : ¬ (ou o ∈ T ∧ ov o ∈ T) := fun h ↦ (Finset.mem_sdiff.mp h.1).2 hoS.1
              simp only [hoW, hoS, hoNotT, and_self, ↓reduceIte] at hS_bd hT_bd ⊢
              have hDS_le : (D_S.filter fun i ↦ ∃ rev, (o, rev) ∈ optPath i).card ≤ D_S.card :=
                Finset.card_filter_le _ _
              have hmul : B + B * Nat.log 2 S.card ≤ B * Nat.log 2 W.card := by
                calc B + B * Nat.log 2 S.card = B * (Nat.log 2 S.card + 1) := by ring
                  _ ≤ B * Nat.log 2 W.card := Nat.mul_le_mul_left B hlogS
              omega
            · have hDS0 := hDS_zero_of_notS hoS
              simp only [hoW, hoS, and_self, ↓reduceIte] at hS_bd ⊢
              by_cases hoT : ou o ∈ T ∧ ov o ∈ T
              · simp only [hoT, and_self, ↓reduceIte] at hT_bd
                have hmul : B * Nat.log 2 T.card ≤ B * Nat.log 2 W.card :=
                  Nat.mul_le_mul_left B hlogT
                omega
              · simp only [hoT, ↓reduceIte] at hT_bd
                omega
          · simp only [hoW, ↓reduceIte]
            have hoNotS : ¬ (ou o ∈ S ∧ ov o ∈ S) := fun h ↦ hoW ⟨hSW h.1, hSW h.2⟩
            have hoNotT : ¬ (ou o ∈ T ∧ ov o ∈ T) := fun h ↦ hoW ⟨hTW h.1, hTW h.2⟩
            have hDS0 := hDS_zero_of_notS hoNotS
            simp only [hoNotS, hoNotT, ↓reduceIte] at hS_bd hT_bd
            omega
        heavy_swallow_bound := by
          intro h
          rw [List.map_append, List.sum_append]
          have hS_bd := outS.heavy_swallow_bound h
          have hT_bd := outT.heavy_swallow_bound h
          have hnoHC_plain : ∀ h' : Heavy, hu h' ∈ W → hv h' ∈ W →
              ¬ ((hu h' ∈ S ∧ hv h' ∉ S) ∨ (hv h' ∈ S ∧ hu h' ∉ S)) := by
            intro h' h1 h2 hc; exact hnoHeavyCross h' h1 h2 (by simpa [sym2Crosses_mk] using hc)
          -- Compare ∑_{P_S} init + ∑_{P_T} itin_T to ∑_{P_W} init
          have hsum_split : ∑ i ∈ P_S, movHeavyCount h (initItin i) +
              ∑ i ∈ P_T, movHeavyCount h (initItin i) ≤
              ∑ i ∈ P_W, movHeavyCount h (initItin i) := by
            rw [← Finset.sum_union hdisj_PS_PT]
            exact Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _)
              (Finset.filter_subset _ _))
          by_cases hhW : hu h ∈ W ∧ hv h ∈ W
          · simp only [hhW, and_self, ↓reduceIte]
            by_cases hhS : hu h ∈ S ∧ hv h ∈ S
            · have hhNotT : ¬ (hu h ∈ T ∧ hv h ∈ T) := fun ht ↦ (Finset.mem_sdiff.mp ht.1).2 hhS.1
              simp only [hhS, hhNotT, and_self, ↓reduceIte] at hS_bd hT_bd
              have hT_supp : ∑ i ∈ P_T, movHeavyCount h (itin_T i) ≤
                  ∑ i ∈ P_T, movHeavyCount h (initItin i) +
                  ∑ i ∈ P_T, crossingMovCount hu hv S (initItin i) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum fun i hiT ↦ ?_
                simp only [itin_T]
                split_ifs with hzero
                · omega
                · rcases Finset.mem_filter.mp hiT with ⟨hiW, hsrcNotS⟩
                  have hsrcT : src i ∈ T := Finset.mem_sdiff.mpr ⟨isActiveChain_start_mem (hinit i hiW), hsrcNotS⟩
                  have hdstT : dst i ∈ T := Finset.mem_sdiff.mpr
                    ⟨isActiveChain_end_mem (hinit i hiW),
                      ((isOptChain_same_side hnoOptCross (hopt i hiW)).2 hsrcNotS).1⟩
                  exact suppressExcursions_heavy_in_S hnoHC_plain h hsrcT hdstT (hinit i hiW)
              have hPT_cross_lt : ∑ i ∈ P_T, crossingMovCount hu hv S (initItin i) < B := by
                have hle : ∑ i ∈ P_T, crossingMovCount hu hv S (initItin i) ≤
                    activeMovCut hu hv P_W initItin S :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                omega
              have hmul : B + B * Nat.log 2 S.card ≤ B * Nat.log 2 W.card := by
                calc B + B * Nat.log 2 S.card = B * (Nat.log 2 S.card + 1) := by ring
                  _ ≤ B * Nat.log 2 W.card := Nat.mul_le_mul_left B hlogS
              omega
            · simp only [hhS, ↓reduceIte] at hS_bd
              have hT_supp : ∑ i ∈ P_T, movHeavyCount h (itin_T i) ≤
                  ∑ i ∈ P_T, movHeavyCount h (initItin i) := by
                refine Finset.sum_le_sum fun i hiT ↦ ?_
                simp only [itin_T]
                split_ifs with hzero
                · exact le_rfl
                · rcases Finset.mem_filter.mp hiT with ⟨hiW, hsrcNotS⟩
                  have hsrcT : src i ∈ T := Finset.mem_sdiff.mpr ⟨isActiveChain_start_mem (hinit i hiW), hsrcNotS⟩
                  have hdstT : dst i ∈ T := Finset.mem_sdiff.mpr
                    ⟨isActiveChain_end_mem (hinit i hiW),
                      ((isOptChain_same_side hnoOptCross (hopt i hiW)).2 hsrcNotS).1⟩
                  exact suppressExcursions_heavy_not_in_S hSW hnoHC_plain hhS hsrcT hdstT (hinit i hiW)
              by_cases hhT : hu h ∈ T ∧ hv h ∈ T
              · simp only [hhT, and_self, ↓reduceIte] at hT_bd
                have hmul : B * Nat.log 2 T.card ≤ B * Nat.log 2 W.card :=
                  Nat.mul_le_mul_left B hlogT
                omega
              · simp only [hhT, ↓reduceIte] at hT_bd
                omega
          · simp only [hhW, ↓reduceIte]
            have hhNotS : ¬ (hu h ∈ S ∧ hv h ∈ S) := fun hs ↦ hhW ⟨hSW hs.1, hSW hs.2⟩
            have hhNotT : ¬ (hu h ∈ T ∧ hv h ∈ T) := fun ht ↦ hhW ⟨hTW ht.1, hTW ht.2⟩
            simp only [hhNotS, hhNotT, ↓reduceIte] at hS_bd hT_bd
            have hT_supp : ∑ i ∈ P_T, movHeavyCount h (itin_T i) ≤
                ∑ i ∈ P_T, movHeavyCount h (initItin i) := by
              refine Finset.sum_le_sum fun i hiT ↦ ?_
              simp only [itin_T]
              split_ifs with hzero
              · exact le_rfl
              · rcases Finset.mem_filter.mp hiT with ⟨hiW, hsrcNotS⟩
                have hsrcT : src i ∈ T := Finset.mem_sdiff.mpr ⟨isActiveChain_start_mem (hinit i hiW), hsrcNotS⟩
                have hdstT : dst i ∈ T := Finset.mem_sdiff.mpr
                  ⟨isActiveChain_end_mem (hinit i hiW),
                    ((isOptChain_same_side hnoOptCross (hopt i hiW)).2 hsrcNotS).1⟩
                exact suppressExcursions_heavy_not_in_S hSW hnoHC_plain hhNotS hsrcT hdstT (hinit i hiW)
            omega
        light_preserve := by
          intro ℓ hℓ i hi l
          rcases List.mem_append.mp hℓ with h1 | h2
          · exact outS.light_preserve ℓ h1 i hi l
          · rw [outT.light_preserve ℓ h2 i hi l]
            simp only [itin_T]
            split_ifs
            · rfl
            · exact suppressExcursions_light T l (initItin i)
        direct_heavy_le := by
          intro ℓ hℓ i hi h
          rcases List.mem_append.mp hℓ with h1 | h2
          · exact outS.direct_heavy_le ℓ h1 i hi h
          · refine (outT.direct_heavy_le ℓ h2 i hi h).trans ?_
            simp only [itin_T]
            split_ifs
            · exact le_rfl
            · exact suppressExcursions_directHeavy_le T h (initItin i)
      }⟩
    · -- Base case: no sparse cut exists in W, so W is a single leaf!
      refine ⟨{
        leaves := [⟨W, P_W, initItin⟩]
        dropped := ∅
        dropped_sub := Finset.empty_subset _
        leaves_nonempty := by intro ℓ hℓ; rw [List.mem_singleton.mp hℓ]; exact hW
        leaves_sub := by intro ℓ hℓ; rw [List.mem_singleton.mp hℓ]
        leaves_disj := List.pairwise_singleton _ _
        leaves_cover := by intro u hu; exact ⟨⟨W, P_W, initItin⟩, List.mem_singleton_self _, hu⟩
        leaves_players_sub := by intro ℓ hℓ; rw [List.mem_singleton.mp hℓ]
        leaves_players_disj := List.pairwise_singleton _ _
        leaves_players_disj_dropped := by intro ℓ _; exact Finset.disjoint_empty_right _
        players_cover := by intro i hi; exact Or.inr ⟨⟨W, P_W, initItin⟩, List.mem_singleton_self _, hi⟩
        leaf_chain := by intro ℓ hℓ i hi; rw [List.mem_singleton.mp hℓ] at hi ⊢; exact hinit i hi
        leaf_min_cut := by
          intro ℓ hℓ A hAW hAne hAneW
          rw [List.mem_singleton.mp hℓ] at hAW hAneW ⊢
          -- Choose the smaller side S ∈ {A, W \ A}
          by_cases h2A : 2 * A.card ≤ W.card
          · by_contra hlt
            push Not at hlt
            dsimp only at hlt
            have hfix0 : regionFixedCut hu hv ou ov W A = 0 := by
              by_contra hne
              have : 1 ≤ regionFixedCut hu hv ou ov W A := Nat.pos_of_ne_zero hne
              have : B ≤ B * regionFixedCut hu hv ou ov W A := by
                simpa using Nat.mul_le_mul_left B this
              omega
            have hmovLt : activeMovCut hu hv P_W initItin A < B := by
              rw [hfix0, mul_zero, zero_add] at hlt; exact hlt
            exact hsparse ⟨A, hAW, hAne, hAneW, h2A, hfix0, hmovLt⟩
          · set S := W \ A
            have hSW : S ⊆ W := Finset.sdiff_subset
            have hSne : S.Nonempty := Finset.sdiff_nonempty.mpr (fun h ↦ hAneW (Finset.Subset.antisymm hAW h))
            have hSneW : S ≠ W := by
              intro hEq
              obtain ⟨x, hxA⟩ := hAne
              have hxW : x ∈ W := hAW hxA
              rw [← hEq] at hxW
              exact (Finset.mem_sdiff.mp hxW).2 hxA
            have h2S : 2 * S.card ≤ W.card := by
              have : S.card = W.card - A.card := Finset.card_sdiff_of_subset hAW
              omega
            have hfixEq : regionFixedCut hu hv ou ov W S = regionFixedCut hu hv ou ov W A :=
              regionFixedCut_sdiff hu hv ou ov hAW
            have hmovEq : activeMovCut hu hv P_W initItin S = activeMovCut hu hv P_W initItin A := by
              unfold activeMovCut
              refine Finset.sum_congr rfl fun i hi ↦ crossingMovCount_sdiff hAW (hinit i hi)
            by_contra hlt
            push Not at hlt
            dsimp only at hlt
            have hfix0 : regionFixedCut hu hv ou ov W S = 0 := by
              rw [hfixEq]
              by_contra hne
              have : 1 ≤ regionFixedCut hu hv ou ov W A := Nat.pos_of_ne_zero hne
              have : B ≤ B * regionFixedCut hu hv ou ov W A := by
                simpa using Nat.mul_le_mul_left B this
              omega
            have hmovLt : activeMovCut hu hv P_W initItin S < B := by
              rw [hmovEq]; rw [hfixEq] at hfix0; rw [hfix0, mul_zero, zero_add] at hlt; exact hlt
            exact hsparse ⟨S, hSW, hSne, hSneW, h2S, hfix0, hmovLt⟩
        dropped_opt_bound := by intro o; simp
        heavy_swallow_bound := by intro h; simp
        light_preserve := by intro ℓ hℓ i hi l; rw [List.mem_singleton.mp hℓ]
        direct_heavy_le := by intro ℓ hℓ i hi h; rw [List.mem_singleton.mp hℓ]
      }⟩

end Decomposition

end TruthMines.Results.ShapleyPoSLogLog
