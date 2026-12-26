module

public import TruthMines.Results.DeligneEulerSums.Generators

/-!
# Ordered finite differences on the endpoint orbit

Commutators give Lyndon words. Ordered products of differences detect
*all* words. The same parity estimate suppresses the variation of the
loop substitution in both arguments. We allow passage to a subgroup
to keep the algebraic coefficients of a proposed relation fixed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor

variable {A B f g : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {k : Shift r} {s : Γ} {u v : List Bool} {a b : ℂ}
    {n : ℕ} {H : Subgroup Γ}

theorem Pivot.unit (hf : aug f = 1) : Pivot [] 1 f where
  layer := Layer.unit hf
  odd := by rw [← aug_apply, hf, sub_self]; exact .zero _
  before w hw _ lt := by
    obtain rfl : w = [] := List.length_eq_zero_iff.mp hw
    exact (lt_irrefl _ lt).elim

theorem Pivot.rescale (p : Pivot u a f) (z : ℂ) : Pivot u (a*z) (z • f) where
  layer := p.layer.smul (Multiple.self z)
  odd := by
    rw [Series.smul_apply, smul_eq_mul, mul_comm z, ← sub_mul, ← mul_assoc]
    exact p.odd.mul (.self z)
  before w hw hd lt := by
    rw [Series.smul_apply, smul_eq_mul, mul_comm z, ← mul_assoc]
    exact (p.before _ hw hd lt).mul (.self z)

theorem Pivot.congr (p : Pivot u a f) (h : (g-f).OrderGE (u.length+1)) :
    Pivot u a g := by
  simpa using p.add_even (Layer.of_order _ _ h)

theorem Shift.Level.scale (hs : k.Level n s) (j : ℕ) :
    (k.D (s^j) - (j:ℂ) • k.D s).OrderGE (n+1) := by
  intro w hw
  rw [Series.sub_apply, Series.smul_apply, smul_eq_mul, hs.apply_pow _ (by omega), sub_self]

theorem Test.pow (h : Test k u a s) (hj : 0 < n) :
    Test k u (a*n) (s^n) where
  level := h.level.pow _
  positive := h.positive
  nz := mul_ne_zero h.nz (Nat.cast_ne_zero.mpr hj.ne')
  path := (h.path.rescale _).congr (h.level.scale n)
  even := by
    have ht : (Shift.ordinaryShift r).Level u.length s := ⟨h.level.ia, h.level.ia.map _⟩
    rw [← mul_assoc]
    exact (h.even.smul (Multiple.self (n:ℂ))).congr (ht.scale n)

namespace Shift

variable (k)

/-- The span is taken on the Betti side, before applying the comparison. -/
def orbitSpan (H : Subgroup Γ) : Submodule ℂ Series₂ :=
  Submodule.span ℂ {f | ∃ s ∈ H, f = 1 + k.D s}

theorem mem_orbitSpan (hs : s ∈ H) : 1 + k.D s ∈ k.orbitSpan H :=
  Submodule.subset_span ⟨s, hs, rfl⟩

theorem unit_mem (H : Subgroup Γ) : 1 ∈ k.orbitSpan H := by
  simpa [k.identity] using k.mem_orbitSpan H.one_mem

def difference (s : Γ) (f : Series₂) :=
  (1 + k.D s) * r.act r.ι s f - f

theorem difference_mem (hs : s ∈ H) (hf : f ∈ k.orbitSpan H) :
    k.difference s f ∈ k.orbitSpan H := by
  unfold orbitSpan at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨t, ht, rfl⟩ := h
    have e : k.difference s (1 + k.D t) = (1 + k.D (s*t)) - (1 + k.D t) := by
      rw [difference, map_add, map_one, mul_add, mul_one, ← k.law]
      abel
    rw [e]
    exact (k.orbitSpan H).sub_mem (k.mem_orbitSpan (H.mul_mem hs ht)) (k.mem_orbitSpan ht)
  | zero => simp [difference]
  | add y z _ _ hy hz =>
    rw [show k.difference s (y+z) = k.difference s y + k.difference s z by
      simp only [difference, map_add, mul_add]; abel]
    exact (k.orbitSpan H).add_mem hy hz
  | smul a y _ hy =>
    simpa [difference, map_smul, mul_smul_comm, smul_sub] using
      (k.orbitSpan H).smul_mem a hy

variable {k}

/-- A single finite difference acts on the leading symbols as left
multiplication modulo two. -/
theorem difference_pivot (h : Test k u a s) (p : Pivot v b f) :
    Pivot (u ++ v) (a*b) (k.difference s f) := by
  have he := (Layer.inertia h.level.ia.ker h.even h.positive p.layer).left
    (by simp [k.aug_zero] : aug (1+k.D s) = 1)
  rw [mul_assoc, ← List.length_append, ← List.count_append] at he
  convert (h.path.mul p).add_even he using 1
  unfold difference
  simp only [mul_sub, add_mul, one_mul]
  abel

theorem append_pivot (h : Test k u a s) (hs : s ∈ H)
    (hf : f ∈ k.orbitSpan H) (p : Pivot v b f) (hb : b ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ g ∈ k.orbitSpan H, Pivot (u ++ v) c g :=
  ⟨_, mul_ne_zero h.nz hb, _, k.difference_mem hs hf, difference_pivot h p⟩

theorem list_pivots {P : ℕ → Prop} (tests : ∀ i, P i → ∃ a s, s ∈ H ∧ Test k (word [i]) a s)
    (w : List ℕ) (hw : ∀ i ∈ w, P i) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ g ∈ k.orbitSpan H, Pivot (word w) c g := by
  induction w with
  | nil => exact ⟨1, one_ne_zero, 1, k.unit_mem H, .unit (by simp)⟩
  | cons i w ih =>
    obtain ⟨a,s,hs,h⟩ := tests i (hw i (by simp))
    obtain ⟨b,hb,f,hf,p⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    rw [show i::w = [i] ++ w by rfl, word_append]
    exact append_pivot h hs hf p hb

end Shift

theorem Generators.restricted {r : Actor A Γ} {k : Shift r} (h : Generators k B)
    (hp : ∀ s, r.χ s = 1 → ∃ n : ℕ, 0 < n ∧ s^n ∈ H)
    (i) (hi : Odd i) : ∃ a s, s ∈ H ∧ Test k (word [i]) a s := by
  obtain ⟨a,s,t⟩ := h.tests ⟨[i], Deligne.single hi⟩
  obtain ⟨n, hn, hs⟩ := hp s t.level.ia.ker
  exact ⟨_, _, hs, t.pow hn⟩

end TruthMines.Results.DeligneEulerSums
