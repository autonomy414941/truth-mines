module

public import TruthMines.Results.CycleColoring.Substitution

/-!
# Factoring across missing sites

The one-hole identity for the interval coefficients follows by extracting
one occurrence of the new letter. A cycle law with these one-site
marginals then has the full joint independence property.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring

open Series

namespace Series

variable {α : Type} [Fintype α]

theorem embed_split (f : Series α) (g : Series (Option α))
    (u : List α) (v : List (Option α)) :
    cf (embed f * (letter none * g)) (u.map some ++ none :: v) = cf f u * cf g v := by
  classical
  induction u generalizing f with
  | nil =>
    have h : tail none (embed f) = 0 := by ext; simp [embed, subst_cons, choices]
    rw [List.map_nil, List.nil_append, cf_mul_cons, h, cf_letter_mul]
    simp [embed]
  | cons i u ih =>
    have h : tail (some i) (embed f) = embed (tail i f) := by
      ext; simp [embed, subst_cons, choices]
    rw [List.map_cons, List.cons_append, cf_mul_cons, h, cf_letter_mul, ih]
    simp

theorem extract_gap {c : Series α}
    (ht : expand c = Tuning.trans (letter none) (embed c)) (u v : List α) :
    ∑ i, cf c (u ++ i :: v) = cf c u * cf c v := by
  rw [← expand_one, ht, Tuning.trans_eq (letter_nil _), cf_add, embed_none, zero_add,
    mul_assoc, embed_split, ← ht, expand, subst_map]

end Series

namespace Tuning

variable {q : ℕ} (p : Tuning q) {α β : Type} {X : Fin q → Series α} {c : Series α}

theorem alphabet : p.Letters (letter (α := Fin q)) := ⟨letter_nil, scale_letter p.t⟩

theorem Solves.subst_vars (hX : p.Letters X) (hc : p.Solves X c) (S : β → Finset α) :
    p.Solves (fun i => subst S (X i)) (subst S c) := by
  refine ⟨hc.one, ?_⟩
  have h := congrArg (subst S) hc.eqn
  have hnil (i) : cf (1 + X i * p.shift c) [] = 1 := by simp [hX.zero]
  simp only [term, subst_inv S (by simp [p.D_nil hc.one] : cf (scale p.t (p.D c)) [] = 1),
    subst_inv S (p.D_nil hc.one), map_add, subst_smul, map_sum, map_mul, subst_inv S (hnil _),
    map_one, subst_scale] at h
  simp only [D, shift, map_sub, subst_smul, subst_scale] at h
  exact h

variable {C : Series (Fin q)}

theorem solves_expand (hc : p.Solves letter C) :
    p.Solves (fun i : Fin q => letter (some i) + letter none) (expand C) := by
  simpa only [show subst (choices true) = (expand (α := Fin q)) from rfl, expand_letter]
    using Solves.subst_vars p p.alphabet hc (choices true)

theorem expanded (hcard : (q : ℝ) * p.t = (1 + p.t) ^ 2) (hc : p.Solves letter C) :
    expand C = trans (letter none) (embed C) := by
  have hm : p.Letters (fun i : Fin q => letter (some i)) :=
    ⟨fun _ => letter_nil _, fun _ => scale_letter _ _⟩
  have he : p.Solves (fun i => letter (some i)) (embed C) := by
    simpa only [show subst (choices false) = (embed (α := Fin q)) from rfl, embed_letter]
      using Solves.subst_vars p p.alphabet hc (choices false)
  have he' := p.solves_expand hc
  exact p.unique (Letters.add p hm (letter_nil none) (scale_letter p.t _)) he'
    (p.translate hcard (letter_nil none) (scale_letter p.t _) hm he)

theorem gap (hcard : (q : ℝ) * p.t = (1 + p.t) ^ 2) (hc : p.Solves letter C)
    (u v : List (Fin q)) :
    ∑ i, cf C (u ++ i :: v) = cf C u * cf C v := extract_gap (p.expanded hcard hc) u v

theorem symmetric (hc : p.Solves letter C) (e : Equiv.Perm (Fin q)) : relabel e C = C := by
  have h : p.Solves (fun i => letter (e.symm i)) (relabel e C) := by
    simpa only [show subst (fun i => {e i}) = relabel e from rfl, relabel_letter]
      using Solves.subst_vars p p.alphabet hc (fun i => {e i})
  refine p.unique p.alphabet ⟨h.one, ?_⟩ hc
  rw [h.eqn, Equiv.sum_comp e.symm (fun i => term (letter i) (p.shift (relabel e C)))]

end Tuning

section

variable {α : Type} [Fintype α] {p c : List α → ℝ}

theorem marginal_interval (gap : ∀ u v, ∑ i, c (u ++ i :: v) = c u * c v)
    (u : List α) (ws : List (List α)) :
    marginal c u ws = c u * (ws.map c).prod := by
  induction ws generalizing u with
  | nil => simp [marginal]
  | cons v vs ih =>
    rw [marginal, List.map_cons, List.prod_cons]
    simp only [ih, ← Finset.sum_mul, gap, mul_assoc]

theorem marginal_cycle (gap : ∀ u v, ∑ i, c (u ++ i :: v) = c u * c v)
    (hole : ∀ w, w ≠ [] → ∑ i, p (i :: w) = c w)
    (blocks : List (List α)) (h : 2 ≤ blocks.length + blocks.flatten.length) :
    marginal p [] blocks = (blocks.map c).prod := by
  cases blocks with
  | nil => simp at h
  | cons u us =>
    suffices ∀ v, 0 < v.length + us.length →
        ∑ i, marginal p (i :: v) us = marginal c v us by
      rw [marginal, show (∑ i, marginal p ([] ++ i :: u) us) = marginal c u us from
        this u (by cases us <;> simp at h ⊢; omega), marginal_interval gap]
      simp
    clear h u
    induction us with
    | nil =>
      intro v hv
      simp only [marginal]
      exact hole v (List.length_pos_iff.mp (by simpa using hv))
    | cons w ws ih =>
      intro v _
      simp only [marginal, List.cons_append]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => ih _ (by simp)

end

end TruthMines.Results.CycleColoring
