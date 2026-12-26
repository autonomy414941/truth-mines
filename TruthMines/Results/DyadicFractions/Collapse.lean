module

public import TruthMines.Results.GeometricFractions.Monomials

/-!
# Collapsing equal and inactive rows

In a limit of windows the distinctions between rows may disappear
entirely. After removing any transient distinctions, formal independence
of one representative of each nonzero row still detects the constant
coefficient of every relation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.GeometricFractions MvPolynomial
open scoped PowerSeries

variable {K I : Type} [Field K] {b : Pattern I K} {σ : K →+* ℝ}

structure StableRows (σ : K →+* ℝ) (t : ℕ → I → K) : Prop where
  nonneg : ∀ n i, 0 ≤ σ (t n i)
  finite : ∀ i, (Set.range (fun n => σ (t n i))).Finite
  active : ∀ i, (fun n => t n i) ≠ 0 → ∃ᶠ n in atTop, t n i ≠ 0
  separate : ∀ i j, (fun n => t n i) ≠ (fun n => t n j) → ∃ᶠ n in atTop, t n i ≠ t n j

private theorem eq_of_same {i j : I} (h : (fun n => b.t n i) = (fun n => b.t n j)) :
    b.y 0 i = b.y 0 j := by
  have he (k n : ℕ) : b.pair k n i = b.pair k n j := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => simp only [Pattern.pair,ih,show b.t n i = b.t n j from congrFun h n]
  unfold Pattern.y
  congr 1
  · ext k
    simp only [Pattern.G,PowerSeries.coeff_mk,Pattern.g,he]
  · congr 1
    ext k
    simp only [Pattern.H,PowerSeries.coeff_mk,Pattern.h,he]

private theorem zero_of_idle {i : I} (h : (fun n => b.t n i) = 0) : b.y 0 i = 0 := by
  have he (k n : ℕ) : (b.pair k n i).2 = 0 := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => simp [Pattern.pair,ih,show b.t n i = 0 from congrFun h n,slope]
  have hg : b.G 0 i = 0 := by
    ext k
    simp [Pattern.G,Pattern.g,he]
  rw [Pattern.y,hg,zero_mul]

variable [Infinite K] [CharZero K] [Fintype I]

theorem StableRows.constant (hd : StableRows σ b.t) {P : Form I K} (h : read (b.y 0) P = 0) :
    P.coeff 0 = 0 := by
  let row (i : I) := fun n => b.t n i
  let T := {x : ℕ → K | x ∈ Set.range row ∧ x ≠ 0}
  have ht : T.Finite := (Set.finite_range row).subset fun _ h => h.1
  let := ht.fintype
  choose p hp using (show ∀ x : T, ∃ i, row i = x.val from fun x => x.property.1)
  have he : Distinct σ (b.orbit.reindex p).t := by
    refine ⟨fun n x => hd.nonneg n (p x),fun x => hd.finite (p x),?_,?_⟩
    · intro x
      exact hd.active (p x) ((hp x).symm ▸ x.property.2 : row (p x) ≠ 0)
    · intro x y hxy
      exact hd.separate (p x) (p y) (fun h => hxy (Subtype.ext ((hp x).symm.trans (h.trans (hp y)))))
  let g (i : I) : Form T K :=
    if hi : row i = 0 then 0 else X ⟨row i,Set.mem_range_self i,hi⟩
  let f : Form I K →+* Form T K := eval₂Hom C g
  have hh : (read ((b.orbit.reindex p).y 0)).comp f = read (b.y 0) := by
    ext i : 1
    · apply RingHom.ext
      intro c
      simp [f]
    simp [f,g]
    split_ifs with hi
    · rw [map_zero,zero_of_idle hi]
    · rw [read_X]
      exact eq_of_same (hp ⟨row i,Set.mem_range_self i,hi⟩)
  have hc : (constantCoeff : Form T K →+* K[X]).comp f = constantCoeff := by
    ext i : 1
    · apply RingHom.ext
      intro c
      simp [f]
    simp [f,g]
    split_ifs <;> simp
  have hz := Orbit.independent he 0 (f P) ((DFunLike.congr_fun hh P).trans h)
  change constantCoeff P = 0
  rw [← hc,RingHom.comp_apply,hz,map_zero]

def origin (d : I → ℕ) : Index d := ⟨0,fun _ => Nat.zero_le _⟩

theorem StableRows.visible (hd : StableRows σ b.t) (d : I → ℕ)
    (W : Index d → K[X]) (hw : W (origin d) ≠ 0) :
    ∑ j, (W j : K⟦X⟧) * b.terms d j ≠ 0 := by
  intro he
  obtain ⟨P,hP,hc⟩ := b.relation d he
  exact hw ((hc (origin d)).symm.trans (hd.constant hP))

end TruthMines.DyadicFractions
