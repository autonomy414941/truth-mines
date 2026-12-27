module

public import TruthMines.Results.SymplecticOdd.Inputs
public import TruthMines.Results.SymplecticOdd.Turns
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

open Function

variable {V : Type} [AddCommGroup V] [Module ℝ V] {T : V →ₗ[ℝ] V}
  {E F : Submodule ℝ V} {n : ℕ} {s : Finset (Fin n)}
  {w : V [⋀^Fin n]→ₗ[ℝ] ℝ} {v : Fin n → V}

lemma single_turn {k : Fin n} (hk : v k ∈ E) (hT : Turn T E)
    (hw : ∀ x ∈ E, w (update v k (T x)) = w (update v k x)) : w v = 0 := by
  have h := hw (T (v k)) (hT.stable _ hk)
  rw [hT.sq _ hk,w.map_update_neg,w.map_update_add,hw _ hk,update_eq_self] at h
  linarith

lemma last_input (hw : ∀ u, (∀ i, u i ∈ F) → w (T ∘ u) = w u)
    (hT : Turn T E) (hef : E ≤ F) (hv : ∀ i, v i ∈ F) {k : Fin n} (hk : v k ∈ E)
    (he : ∀ i, i ≠ k → T (v i) = v i) : w v = 0 := by
  apply single_turn hk hT
  intro x hx
  have e : T ∘ update v k x = update v k (T x) := by
    funext i
    by_cases hi : i = k
    · simp [hi]
    · simp [hi,he i hi]
  rw [← e]
  apply hw
  intro i
  by_cases hi : i = k
  · simpa [hi] using hef hx
  · simpa [hi] using hv i

lemma last_with_pair (hw : ∀ u, (∀ i, u i ∈ F) → w (T ∘ u) = w u)
    (hT : Turn T E) (hef : E ≤ F) (hv : ∀ i, v i ∈ F) {i j k : Fin n}
    (hi : v i ∈ E) (hk : v k ∈ E) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (eij : T (v i) = v j) (he : ∀ l, l ≠ i → l ≠ j → l ≠ k → T (v l) = v l) :
    w v = 0 := by
  apply single_turn hk hT
  intro x hx
  have hm (a) : update v k x a ∈ F := by
    by_cases ha : a = k
    · simpa [ha] using hef hx
    · simpa [ha] using hv a
  refine Eq.trans ?_ (hw _ hm)
  symm
  apply rotate_two hij
  · simp [hik,hjk,eij]
  · have hh := hT.sq _ hi
    rw [eij] at hh
    simp [hik,hjk,hh]
  · intro l hli hlj
    by_cases hl : l = k
    · simp [hl]
    · simp [hl,he l hli hlj hl]

def turns (T : V →ₗ[ℝ] V) (b : Bool → V) (p : Bool × Bool) : V :=
  if p.2 then T (b p.1) else b p.1

lemma turns_pair {b : Bool → V} (hs : s.card = 3)
    (hm : ∀ i ∈ s, v i ∈ Set.range (turns T b)) (hn : w v ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ T (v i) = v j := by
  have hp : ∀ i, ∃ p, i ∈ s → turns T b p = v i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨p,h⟩ := hm i hi
      exact ⟨p,fun _ => h⟩
    · exact ⟨(false,false),fun h => (hi h).elim⟩
  choose p h using hp
  obtain ⟨i,hi,j,hj,hij,ep⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := s) (t := Finset.univ) (f := fun i => (p i).1) (by simp [hs])
    (fun _ _ => Finset.mem_univ _)
  have eb : (p i).2 ≠ (p j).2 := by
    intro e
    have eqp : p i = p j := Prod.ext ep e
    exact hn (w.map_eq_zero_of_eq v (by rw [← h i hi,← h j hj,eqp]) hij)
  cases ei : (p i).2
  · have ej : (p j).2 = true := by cases ej : (p j).2 <;> simp_all
    exact ⟨i,hi,j,hj,hij,by rw [← h i hi,← h j hj]; simp [turns,ei,ej,ep]⟩
  · have ej : (p j).2 = false := by cases ej : (p j).2 <;> simp_all
    exact ⟨j,hj,i,hi,hij.symm,by rw [← h i hi,← h j hj]; simp [turns,ei,ej,ep]⟩

variable [FiniteDimensional ℝ V]

/-- A fixed-free third root of unity in dimension at most four
kills every odd exterior degree, also with extra fixed inputs. -/
lemma Turn.zero (hT : Turn T E) (hef : E ≤ F)
    (hw : ∀ u, (∀ i, u i ∈ F) → w (T ∘ u) = w u)
    (hs : Odd s.card) (hv : ∀ i, v i ∈ F)
    (hp : ∀ i ∈ s, v i ∈ E) (hm : ∀ i ∉ s, T (v i) = v i) : w v = 0 := by
  classical
  by_contra hn
  obtain ⟨b,hb,he⟩ := hT.generators
  let B (i : Fin n) := if i ∈ s then Set.range (turns T b) else {v i}
  have hm' (i) : v i ∈ Submodule.span ℝ (B i) := by
    by_cases hi : i ∈ s
    · simp only [B,hi,↓reduceIte]
      exact he (hp i hi)
    · apply Submodule.subset_span
      simp [B,hi]
  obtain ⟨u,hu,hu'⟩ := choose_inputs hn hm'
  have hon (i) (hi : i ∈ s) : u i ∈ Set.range (turns T b) := by
    simpa [B,hi] using hu' i
  have hoff (i) (hi : i ∉ s) : u i = v i := by simpa [B,hi] using hu' i
  have hpu (i) (hi : i ∈ s) : u i ∈ E := by
    obtain ⟨p,e⟩ := hon i hi
    rw [← e,turns]
    split
    · exact hT.stable _ (hb _)
    · exact hb _
  have hmu (i) (hi : i ∉ s) : T (u i) = u i := by rw [hoff _ hi,hm i hi]
  have hfu (i) : u i ∈ F := by
    by_cases hi : i ∈ s
    · exact hef (hpu i hi)
    · rw [hoff _ hi]; exact hv i
  have hiu : Injective u := by
    by_contra hi
    exact hu (w.map_eq_zero_of_not_injective u hi)
  have hle : s.card ≤ 4 := by
    have hi := Finset.card_le_card_of_injOn u
      (s := s) (t := Finset.univ.image (turns T b))
      (by
        intro i hi
        obtain ⟨p,e⟩ := hon i hi
        exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,e⟩) hiu.injOn
    exact hi.trans (Finset.card_image_le.trans (by simp))
  have hor : s.card = 1 ∨ s.card = 3 := by obtain ⟨a,ha⟩ := hs; omega
  apply hu
  rcases hor with h|h
  · obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp h
    exact last_input hw hT hef hfu (hpu k (by simp)) (fun i hi => hmu i (by simpa))
  obtain ⟨i,hi,j,hj,hij,eij⟩ := turns_pair h hon hu
  have hc : ((s.erase i).erase j).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,hj⟩),
      Finset.card_erase_of_mem hi,h]
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hc
  have hkm : k ∈ (s.erase i).erase j := by simp [hk]
  simp only [Finset.mem_erase] at hkm
  apply last_with_pair hw hT hef hfu (hpu _ hi) (hpu _ hkm.2.2) hij
    hkm.2.1.symm hkm.1.symm eij
  intro l hli hlj hlk
  apply hmu
  intro hl
  have e : l ∈ (s.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hlj,Finset.mem_erase.mpr ⟨hli,hl⟩⟩
  exact hlk (Finset.mem_singleton.mp (hk ▸ e))

end TruthMines.Results.SymplecticOdd
