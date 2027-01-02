module

public import TruthMines.Combinatorics.SixVertexInducibility.Statement
import TruthMines.Combinatorics.SixVertexInducibility.Proof.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite-Ensemble Rational Graphon Sampling

Proves the pure-kernel rational graphon lower bound for graph inducibility `λ_H`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.Combinatorics.SixVertexInducibility

/-- Ordered pairs `(u, v)` in `Fin n × Fin n` with `u < v`. -/
abbrev UpperPair (n : ℕ) := { uv : Fin n × Fin n // uv.1 < uv.2 }

instance instFintypeUpperPair (n : ℕ) : Fintype (UpperPair n) :=
  Subtype.fintype _

theorem card_upperPair_six : Fintype.card (UpperPair 6) = 15 := by decide

theorem card_perm_six : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Canonical list of the 15 ordered pairs `(u, v)` in `Fin 6` with `u < v`. -/
def pairList6 : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun u =>
    ((List.finRange 6).filter fun v => decide (u < v)).map fun v => (u, v)

theorem mem_pairList6 {u v : Fin 6} : (u, v) ∈ pairList6 ↔ u < v := by
  simp [pairList6, List.mem_flatMap, List.mem_map, List.mem_filter]

private lemma pairList6_nodup : pairList6.Nodup := by decide

/-- 15-bit boolean signature of `H.comap σ` for a permutation `σ : Equiv.Perm (Fin 6)`. -/
def relabelBits (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin 6)) : List Bool :=
  pairList6.map fun uv => decide (H.Adj (σ uv.1) (σ uv.2))

theorem comap_eq_of_relabelBits_eq (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    {σ₁ σ₂ : Equiv.Perm (Fin 6)} (h : relabelBits H σ₁ = relabelBits H σ₂) :
    H.comap σ₁ = H.comap σ₂ := by
  ext u v
  simp only [SimpleGraph.comap_adj]
  rcases lt_trichotomy u v with huv | rfl | huv
  · have hmem : (u, v) ∈ pairList6 := mem_pairList6.mpr huv
    have h1 := List.map_eq_map_iff.mp h (u, v) hmem
    simpa [decide_eq_decide] using h1
  · simp
  · have hmem : (v, u) ∈ pairList6 := mem_pairList6.mpr huv
    have h1 := List.map_eq_map_iff.mp h (v, u) hmem
    have h2 : H.Adj (σ₁ v) (σ₁ u) ↔ H.Adj (σ₂ v) (σ₂ u) := by simpa [decide_eq_decide] using h1
    simpa [H.adj_comm] using h2

/-- Exact `Nat` edge-weight product of a 6-vertex graph `H'` on a part assignment `f : Fin 6 → Fin m`. -/
noncomputable def edgeWtNat {m : ℕ} (p : Fin m → Fin m → ℕ) (Q : ℕ)
    (H' : SimpleGraph (Fin 6)) (f : Fin 6 → Fin m) : ℕ :=
  open Classical in
  ∏ e : UpperPair 6,
    if H'.Adj e.val.1 e.val.2 then p (f e.val.1) (f e.val.2) else Q - p (f e.val.1) (f e.val.2)

/-- Computable `Nat` edge-weight product along `pairList6` for `H.comap σ`. -/
def edgeWtList {m : ℕ} (p : Fin m → Fin m → ℕ) (Q : ℕ)
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin 6)) (f : Fin 6 → Fin m) : ℕ :=
  pairList6.foldl (fun acc uv =>
    acc * (if H.Adj (σ uv.1) (σ uv.2) then p (f uv.1) (f uv.2) else Q - p (f uv.1) (f uv.2))) 1

theorem edgeWtList_eq_edgeWtNat {m : ℕ} (p : Fin m → Fin m → ℕ) (Q : ℕ)
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin 6)) (f : Fin 6 → Fin m) :
    edgeWtList p Q H σ f = edgeWtNat p Q (H.comap σ) f := by
  unfold edgeWtList edgeWtNat
  have hfold : ∀ (l : List (Fin 6 × Fin 6)) (init : ℕ) (g : Fin 6 × Fin 6 → ℕ),
      l.foldl (fun acc x => acc * g x) init = init * (l.map g).prod := by
    intro l init g
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]
      ring
  rw [hfold, one_mul]
  rw [← List.prod_toFinset _ pairList6_nodup]
  symm
  refine Finset.prod_bij (fun (e : UpperPair 6) _ => e.val) ?_ ?_ ?_ ?_
  · intro e _; exact List.mem_toFinset.mpr (mem_pairList6.mpr e.property)
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro uv huv
    have hlt : uv.1 < uv.2 := mem_pairList6.mp (List.mem_toFinset.mp huv)
    exact ⟨⟨uv, hlt⟩, Finset.mem_univ _, rfl⟩
  · intro e _
    simp only [SimpleGraph.comap_adj]

/-- Action of `τ : Equiv.Perm (Fin n)` on `UpperPair n`. -/
def permUpperPair {n : ℕ} (τ : Equiv.Perm (Fin n)) (e : UpperPair n) : UpperPair n :=
  if h : τ e.val.1 < τ e.val.2 then ⟨(τ e.val.1, τ e.val.2), h⟩
  else ⟨(τ e.val.2, τ e.val.1), lt_of_le_of_ne (not_lt.mp h) (fun heq =>
    ne_of_lt e.property (τ.injective heq.symm))⟩

lemma permUpperPair_pos {n : ℕ} (τ : Equiv.Perm (Fin n)) {e : UpperPair n}
    (h : τ e.val.1 < τ e.val.2) :
    permUpperPair τ e = ⟨(τ e.val.1, τ e.val.2), h⟩ := by
  unfold permUpperPair
  simp only [h, ↓reduceDIte]

lemma permUpperPair_neg {n : ℕ} (τ : Equiv.Perm (Fin n)) {e : UpperPair n}
    (h : ¬ τ e.val.1 < τ e.val.2) :
    (permUpperPair τ e).val = (τ e.val.2, τ e.val.1) := by
  unfold permUpperPair
  simp only [h, ↓reduceDIte]

lemma permUpperPair_symm {n : ℕ} (τ : Equiv.Perm (Fin n)) (e : UpperPair n) :
    permUpperPair τ.symm (permUpperPair τ e) = e := by
  unfold permUpperPair
  split_ifs with h1 h2 h3
  · ext <;> simp
  · exfalso; apply h2; simpa using e.property
  · exfalso; exact lt_asymm e.property (by simpa using h3)
  · ext <;> simp

def permUpperPairEquiv {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (UpperPair n) where
  toFun := permUpperPair τ
  invFun := permUpperPair τ.symm
  left_inv := permUpperPair_symm τ
  right_inv e := by simpa using permUpperPair_symm τ.symm e

theorem edgeWtNat_comap {m : ℕ} (p : Fin m → Fin m → ℕ) (hp_sym : ∀ i j, p i j = p j i)
    (Q : ℕ) (H' : SimpleGraph (Fin 6)) (f : Fin 6 → Fin m) (τ : Equiv.Perm (Fin 6)) :
    edgeWtNat p Q (H'.comap τ) (f ∘ τ) = edgeWtNat p Q H' f := by
  unfold edgeWtNat
  refine Finset.prod_equiv (permUpperPairEquiv τ) (by simp) (fun e _ => ?_)
  dsimp only [permUpperPairEquiv, Equiv.coe_fn_mk, Function.comp_apply]
  by_cases h : τ e.val.1 < τ e.val.2
  · rw [permUpperPair_pos τ h]
    dsimp only
    split_ifs with h1
    · rfl
    · exact absurd (SimpleGraph.comap_adj.mp h1) ‹_›
    · exact absurd (SimpleGraph.comap_adj.mpr ‹_›) h1
    · rfl
  · rw [permUpperPair_neg τ h]
    dsimp only
    split_ifs with h1
    · rw [hp_sym]
    · exact absurd ((SimpleGraph.comap_adj.mp h1).symm) ‹_›
    · exact absurd (SimpleGraph.comap_adj.mpr (SimpleGraph.adj_symm H' ‹_›)) h1
    · rw [hp_sym]

/-- Orbit-invariant sum of `edgeWtNat` over all relabelings `H.comap σ` (`σ : Equiv.Perm (Fin 6)`). -/
noncomputable def isoOrbitSum {m : ℕ} (p : Fin m → Fin m → ℕ) (Q : ℕ)
    (H : SimpleGraph (Fin 6)) (f : Fin 6 → Fin m) : ℕ :=
  open Classical in
  ∑ H' ∈ (Finset.univ : Finset (Equiv.Perm (Fin 6))).image (fun σ : Equiv.Perm (Fin 6) => H.comap (σ : Fin 6 → Fin 6)),
    edgeWtNat p Q H' f

theorem isoOrbitSum_comp {m : ℕ} (p : Fin m → Fin m → ℕ) (hp_sym : ∀ i j, p i j = p j i)
    (Q : ℕ) (H : SimpleGraph (Fin 6)) (f : Fin 6 → Fin m) (τ : Equiv.Perm (Fin 6)) :
    isoOrbitSum p Q H (f ∘ τ) = isoOrbitSum p Q H f := by
  unfold isoOrbitSum
  symm
  refine Finset.sum_bij (fun H' _ => H'.comap (τ : Fin 6 → Fin 6)) ?_ ?_ ?_ ?_
  · intro H' hH'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hH' ⊢
    obtain ⟨σ, rfl⟩ := hH'
    refine ⟨σ * τ, ?_⟩
    ext u v
    simp [SimpleGraph.comap_adj]
  · intro H₁ _ H₂ _ heq
    ext u v
    have h := congrArg (fun G : SimpleGraph (Fin 6) => G.Adj (τ.symm u) (τ.symm v)) heq
    simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] at h
    exact eq_iff_iff.mp h
  · intro H' hH'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hH'
    obtain ⟨σ, rfl⟩ := hH'
    refine ⟨H.comap ((σ * τ.symm : Equiv.Perm (Fin 6)) : Fin 6 → Fin 6), ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨σ * τ.symm, rfl⟩
    · ext u v
      simp [SimpleGraph.comap_adj]
  · intro H' _
    exact (edgeWtNat_comap p hp_sym Q H' f τ).symm

/-- `S_6`-orbit of a part-assignment `f : Fin 6 → Fin m`. -/
def orbitFinset {m : ℕ} (f : Fin 6 → Fin m) : Finset (Fin 6 → Fin m) :=
  (Finset.univ : Finset (Equiv.Perm (Fin 6))).image (fun τ : Equiv.Perm (Fin 6) => f ∘ τ)

/-- Upper bound on the stabilizer size of `f : Fin 6 → Fin m` in `Equiv.Perm (Fin 6)`. -/
def stabUpper {m : ℕ} (f : Fin 6 → Fin m) : ℕ :=
  ∏ i : Fin m, Nat.factorial ((Finset.univ : Finset (Fin 6)).filter (fun j => f j = i)).card

/-- Lower bound on the `S_6`-orbit size `|orbitFinset f|` (exact when `stabUpper f ∣ 720`). -/
def multCoeff {m : ℕ} (f : Fin 6 → Fin m) : ℕ :=
  720 / stabUpper f

lemma stabUpper_pos {m : ℕ} (f : Fin 6 → Fin m) : 0 < stabUpper f := by
  unfold stabUpper
  exact Finset.prod_induction _ (fun x => 0 < x) (fun _ _ ha hb => Nat.mul_pos ha hb)
    Nat.one_pos (fun i _ => Nat.factorial_pos _)

theorem multCoeff_le_card_orbitFinset {m : ℕ} (f : Fin 6 → Fin m) :
    multCoeff f ≤ (orbitFinset f).card := by
  classical
  unfold multCoeff
  apply Nat.div_le_of_le_mul
  let stab : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => f ∘ σ = f)
  have hstab : stab.card ≤ stabUpper f := by
    have hinj : Function.Injective (fun (σ : stab) (i : Fin m) =>
        ({ toFun := fun ⟨j, hj⟩ => ⟨σ.1 j, by
              have hfun := congr_fun (Finset.mem_filter.mp σ.2).2 j
              simpa [Function.comp_apply] using hfun.trans hj⟩
           invFun := fun ⟨j, hj⟩ => ⟨σ.1.symm j, by
              have hfun := congr_fun (Finset.mem_filter.mp σ.2).2 (σ.1.symm j)
              simp only [Function.comp_apply, Equiv.apply_symm_apply] at hfun
              exact hfun.symm.trans hj⟩
           left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.1.symm_apply_apply j)
           right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.1.apply_symm_apply j) } :
          Equiv.Perm { j : Fin 6 // f j = i })) := by
      intro σ₁ σ₂ h
      apply Subtype.ext
      apply Equiv.ext
      intro j
      have h' := congrArg (fun φ => (φ (f j) ⟨j, rfl⟩).1) h
      simpa using h'
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe] at hcard
    refine hcard.trans_eq ?_
    rw [Fintype.card_pi]
    unfold stabUpper
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fintype.card_perm, Fintype.card_subtype]
  have hfiber : ∀ g ∈ orbitFinset f,
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin 6) => f ∘ τ = g)).card ≤ stabUpper f := by
    intro g hg
    obtain ⟨τ₀, _, rfl⟩ := Finset.mem_image.mp hg
    refine le_trans ?_ hstab
    refine Finset.card_le_card_of_injOn (fun τ => τ * τ₀.symm) ?_ ?_
    · intro τ hτ
      simp only [stab, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      funext j
      have h1 := congr_fun hτ (τ₀.symm j)
      simpa [Function.comp_apply, Equiv.Perm.mul_apply] using h1
    · intro τ₁ _ τ₂ _ heq
      exact mul_right_cancel heq
  have h720 : (Finset.univ : Finset (Equiv.Perm (Fin 6))).card = 720 := by
    rw [Finset.card_univ, card_perm_six]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm (Fin 6) => f ∘ τ)
    (s := (Finset.univ : Finset (Equiv.Perm (Fin 6)))) (t := orbitFinset f)
    (fun τ _ => Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩)
  have hsum_le : ∑ g ∈ orbitFinset f,
      ((Finset.univ : Finset (Equiv.Perm (Fin 6))).filter (fun τ : Equiv.Perm (Fin 6) => f ∘ τ = g)).card ≤
      ∑ _g ∈ orbitFinset f, stabUpper f :=
    Finset.sum_le_sum (fun g hg => hfiber g hg)
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_le
  have hfib' : (∑ g ∈ orbitFinset f,
      ((Finset.univ : Finset (Equiv.Perm (Fin 6))).filter (fun τ : Equiv.Perm (Fin 6) => f ∘ τ = g)).card) = 720 := by
    rw [← h720]
    convert hfib.symm using 2
  omega

private def countLe {m : ℕ} (f : Fin 6 → Fin m) (c : Fin m) : ℕ :=
  (Finset.univ.filter (fun x : Fin 6 => f x ≤ c)).card

private lemma countLe_comp {m : ℕ} (f : Fin 6 → Fin m) (τ : Equiv.Perm (Fin 6)) (c : Fin m) :
    countLe (f ∘ τ) c = countLe f c := by
  unfold countLe
  refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact τ.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨τ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩, τ.apply_symm_apply y⟩

private lemma monotone_lt_countLe {m : ℕ} {f : Fin 6 → Fin m} (hf : Monotone f) (j : Fin 6) :
    j.val + 1 ≤ countLe f (f j) := by
  unfold countLe
  have hsub : Finset.univ.filter (fun x : Fin 6 => x ≤ j) ⊆
      Finset.univ.filter (fun x : Fin 6 => f x ≤ f j) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hf hx
  have hcard : (Finset.univ.filter (fun x : Fin 6 => x ≤ j)).card = j.val + 1 := by
    rw [← Finset.card_range (j.val + 1)]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
      exact Nat.lt_succ_of_le (Fin.le_def.mp hx)
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, Nat.lt_of_lt_of_le hk j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.lt_succ_iff.mp hk)⟩, rfl⟩
  exact hcard ▸ Finset.card_le_card hsub

private lemma monotone_countLe_le {m : ℕ} {f : Fin 6 → Fin m} (hf : Monotone f)
    {j : Fin 6} {c : Fin m} (hc : c < f j) :
    countLe f c ≤ j.val := by
  unfold countLe
  have hsub : Finset.univ.filter (fun x : Fin 6 => f x ≤ c) ⊆
      Finset.univ.filter (fun x : Fin 6 => x < j) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hle
    exact not_le_of_gt hc (hx.trans' (hf (not_lt.mp hle)))
  have hcard : (Finset.univ.filter (fun x : Fin 6 => x < j)).card = j.val := by
    rw [← Finset.card_range j.val]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
      exact Fin.lt_def.mp hx
    · intro x₁ _ x₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, Nat.lt_trans hk j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hk⟩, rfl⟩
  exact hcard ▸ Finset.card_le_card hsub

theorem monotone_eq_of_perm {m : ℕ} {f₁ f₂ : Fin 6 → Fin m}
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) (τ : Equiv.Perm (Fin 6))
    (h : f₁ = f₂ ∘ τ) : f₁ = f₂ := by
  ext j
  rcases lt_trichotomy (f₁ j) (f₂ j) with hlt | heq | hgt
  · have h1 := monotone_lt_countLe hf₁ j
    have h2 := monotone_countLe_le hf₂ hlt
    have h3 : countLe f₁ (f₁ j) = countLe f₂ (f₁ j) := by rw [h, countLe_comp]
    omega
  · exact congrArg Fin.val heq
  · have h1 := monotone_lt_countLe hf₂ j
    have h2 := monotone_countLe_le hf₁ hgt
    have h3 : countLe f₁ (f₂ j) = countLe f₂ (f₂ j) := by rw [h, countLe_comp]
    omega

theorem orbitFinset_disjoint {m : ℕ} {f₁ f₂ : Fin 6 → Fin m}
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) (hne : f₁ ≠ f₂) :
    Disjoint (orbitFinset f₁) (orbitFinset f₂) := by
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  obtain ⟨τ₁, _, rfl⟩ := Finset.mem_image.mp hg₁
  obtain ⟨τ₂, _, h2⟩ := Finset.mem_image.mp hg₂
  apply hne
  apply monotone_eq_of_perm hf₁ hf₂ (τ₂ * τ₁.symm)
  funext j
  have hj := congr_fun h2 (τ₁.symm j)
  simpa [Function.comp_apply, Equiv.Perm.mul_apply] using hj.symm

/-- Balanced vertex-to-part list of length `q * ∑ i, a i`, repeating part `i` exactly `q * a i` times. -/
def partList {m : ℕ} (a : Fin m → ℕ) (q : ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun i => List.replicate (q * a i) i)

lemma length_partList {m : ℕ} (a : Fin m → ℕ) (q : ℕ) :
    (partList a q).length = q * ∑ i : Fin m, a i := by
  unfold partList
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [← List.sum_toFinset _ (List.nodup_finRange m)]
  have hto : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [hto, Finset.mul_sum]

lemma count_partList {m : ℕ} (a : Fin m → ℕ) (q : ℕ) (i : Fin m) :
    (partList a q).count i = q * a i := by
  unfold partList
  rw [List.count_flatMap]
  simp only [Function.comp_def, List.count_replicate]
  rw [← List.sum_toFinset _ (List.nodup_finRange m)]
  have hto : (List.finRange m).toFinset = Finset.univ := by ext j; simp
  rw [hto]
  have hsum : ∑ j : Fin m, (if (j == i) = true then q * a j else 0) =
      ∑ j : Fin m, (if j = i then q * a i else 0) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma list_card_filter_get_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    ((Finset.univ : Finset (Fin l.length)).filter (fun idx => l[idx.val] = a)).card = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, Finset.card_filter]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [← Finset.card_filter, ih]
    by_cases h : x = a
    · subst h; simp [Nat.add_comm]
    · have h1 : (x == a) = false := beq_false_of_ne h
      simp [h, h1]

/-- Explicit vertex-to-part assignment `Fin n → Fin m`. -/
def partOf {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (q n : ℕ) (v : Fin n) : Fin m :=
  (partList a q).getD v.val ⟨0, hm⟩

lemma part_card_ge {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (q n : ℕ)
    (hn : (∑ i : Fin m, a i) * q ≤ n) (i : Fin m) :
    q * a i ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => partOf hm a q n v = i)).card := by
  rw [← count_partList a q i, ← list_card_filter_get_eq_count (partList a q) i]
  refine Finset.card_le_card_of_injOn
    (fun idx => ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (by rw [length_partList, mul_comm]; exact hn)⟩)
    ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    change (partList a q)[idx.val]?.getD ⟨0, hm⟩ = i
    rw [List.getElem?_eq_getElem idx.isLt]
    exact hidx
  · intro idx₁ _ idx₂ _ h
    exact Fin.ext (Fin.mk.inj h)

/-- Lower bound on the number of injective embeddings `g : Fin k ↪ Fin n` matching `f : Fin k → Fin m`. -/
theorem prod_le_embCount {k n m : ℕ} (partOf : Fin n → Fin m) (f : Fin k → Fin m) :
    ∏ j : Fin k, (((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f j)).card - j.val) ≤
      ((Finset.univ : Finset (Fin k ↪ Fin n)).filter (fun g => ∀ j, partOf (g j) = f j)).card := by
  have hfun : ∀ (k : ℕ) (f : Fin k → Fin m),
      ∏ j : Fin k, (((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f j)).card - j.val) ≤
        ((Finset.univ : Finset (Fin k → Fin n)).filter
          (fun g => Function.Injective g ∧ ∀ j, partOf (g j) = f j)).card := by
    intro k
    induction k with
    | zero =>
      intro f
      simp only [Fin.prod_univ_zero]
      exact Finset.Nonempty.card_pos ⟨Fin.elim0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun a _ _ => a.elim0, fun j => j.elim0⟩⟩
    | succ k ih =>
      intro f
      rw [Fin.prod_univ_castSucc, Fin.val_last]
      let f' : Fin k → Fin m := fun j => f j.castSucc
      have ih' := ih f'
      have hcast : ∀ j : Fin k, ((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f j.castSucc)).card -
          j.castSucc.val =
          ((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f' j)).card - j.val :=
        fun _ => rfl
      simp_rw [hcast]
      let P : Finset (Fin k → Fin n) :=
        Finset.univ.filter (fun g' => Function.Injective g' ∧ ∀ j, partOf (g' j) = f' j)
      let Qset : (Fin k → Fin n) → Finset (Fin n) := fun g' =>
        ((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f (Fin.last k))) \
          (Finset.univ.image g')
      have hQcard : ∀ g' ∈ P,
          ((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f (Fin.last k))).card - k ≤
            (Qset g').card := by
        intro g' _
        have himg : (Finset.univ.image g').card ≤ k :=
          (Finset.card_image_le).trans (by simp)
        have hsdiff : (Qset g').card + ((Finset.univ.filter (fun v => partOf v = f (Fin.last k))) ∩ Finset.univ.image g').card =
            ((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f (Fin.last k))).card :=
          Finset.card_sdiff_add_card_inter _ _
        have hinter : ((Finset.univ.filter (fun v => partOf v = f (Fin.last k))) ∩ Finset.univ.image g').card ≤
            (Finset.univ.image g').card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hsigma : (∏ j : Fin k, (((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f' j)).card - j.val)) *
          (((Finset.univ : Finset (Fin n)).filter (fun v => partOf v = f (Fin.last k))).card - k) ≤
          (P.sigma Qset).card := by
        rw [Finset.card_sigma]
        calc (∏ j : Fin k, _) * _ ≤ P.card * _ := Nat.mul_le_mul_right _ ih'
          _ = ∑ _g' ∈ P, _ := (Finset.sum_const _).symm
          _ ≤ ∑ g' ∈ P, (Qset g').card := Finset.sum_le_sum hQcard
      refine hsigma.trans ?_
      refine Finset.card_le_card_of_injOn (fun ⟨g', v⟩ => Fin.snoc g' v) ?_ ?_
      · rintro ⟨g', v⟩ hgv
        simp only [Finset.mem_coe, Finset.mem_sigma, P, Qset, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image, not_exists] at hgv ⊢
        obtain ⟨⟨hg'_inj, hg'_part⟩, hv_part, hv_not⟩ := hgv
        refine ⟨?_, ?_⟩
        · intro a b hab
          by_cases ha : a = Fin.last k
          · subst ha
            by_cases hb : b = Fin.last k
            · exact hb.symm
            · have hb_lt : b.val < k := by
                have := b.isLt
                have hne : b.val ≠ k := fun h => hb (Fin.ext h)
                omega
              let j : Fin k := ⟨b.val, hb_lt⟩
              have hbj : b = j.castSucc := Fin.ext rfl
              rw [hbj, Fin.snoc_last, Fin.snoc_castSucc] at hab
              exact absurd hab.symm (hv_not j)
          · have ha_lt : a.val < k := by
              have := a.isLt
              have hne : a.val ≠ k := fun h => ha (Fin.ext h)
              omega
            let i : Fin k := ⟨a.val, ha_lt⟩
            have hai : a = i.castSucc := Fin.ext rfl
            by_cases hb : b = Fin.last k
            · subst hb
              rw [hai, Fin.snoc_castSucc, Fin.snoc_last] at hab
              exact absurd hab (hv_not i)
            · have hb_lt : b.val < k := by
                have := b.isLt
                have hne : b.val ≠ k := fun h => hb (Fin.ext h)
                omega
              let j : Fin k := ⟨b.val, hb_lt⟩
              have hbj : b = j.castSucc := Fin.ext rfl
              rw [hai, hbj, Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
              rw [hai, hbj]
              exact congrArg Fin.castSucc (hg'_inj hab)
        · intro j
          by_cases hj : j = Fin.last k
          · subst hj; simpa [Fin.snoc_last] using hv_part
          · have hj_lt : j.val < k := by
              have := j.isLt
              have hne : j.val ≠ k := fun h => hj (Fin.ext h)
              omega
            let i : Fin k := ⟨j.val, hj_lt⟩
            have hji : j = i.castSucc := Fin.ext rfl
            rw [hji, Fin.snoc_castSucc]
            exact hg'_part i
      · rintro ⟨g₁, v₁⟩ _ ⟨g₂, v₂⟩ _ heq
        have hv : v₁ = v₂ := by
          have := congr_fun heq (Fin.last k)
          simpa [Fin.snoc_last] using this
        have hg : g₁ = g₂ := by
          funext i
          have := congr_fun heq i.castSucc
          simpa [Fin.snoc_castSucc] using this
        subst hv hg
        rfl
  refine (hfun k f).trans_eq ?_
  refine Finset.card_bij (fun g hg => ⟨g, (Finset.mem_filter.mp hg).2.1⟩) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact hg.2
  · intro g₁ _ g₂ _ h
    exact congrArg (fun (e : Fin k ↪ Fin n) => (e : Fin k → Fin n)) h
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.injective, hg⟩, rfl⟩

/-- Sampled graph `G_ω` on `Fin n` from edge-probability matrix `p / Q` and part assignment `partOf`. -/
def sampleGraph {m n Q : ℕ} (p : Fin m → Fin m → ℕ) (_hp_sym : ∀ i j, p i j = p j i)
    (partOf : Fin n → Fin m) (ω : UpperPair n → Fin Q) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v,
    if huv : u < v then (ω ⟨(u, v), huv⟩).val < p (partOf u) (partOf v)
    else (ω ⟨(v, u), lt_of_le_of_ne (not_lt.mp huv) h.symm⟩).val < p (partOf v) (partOf u)
  symm := ⟨fun u v ⟨h, hlt⟩ => by
    refine ⟨h.symm, ?_⟩
    by_cases huv : u < v
    · have hvu : ¬ v < u := lt_asymm huv
      simp only [huv, ↓reduceDIte] at hlt
      simp only [hvu, ↓reduceDIte]
      exact hlt
    · have hvu : v < u := lt_of_le_of_ne (not_lt.mp huv) h.symm
      simp only [huv, ↓reduceDIte] at hlt
      simp only [hvu, ↓reduceDIte]
      exact hlt⟩
  loopless := ⟨fun u ⟨h, _⟩ => h rfl⟩

/-- Map `UpperPair 6 → UpperPair n` induced by an embedding `g : Fin 6 ↪ Fin n`. -/
def mapPair {n : ℕ} (g : Fin 6 ↪ Fin n) (e : UpperPair 6) : UpperPair n :=
  if h : g e.val.1 < g e.val.2 then ⟨(g e.val.1, g e.val.2), h⟩
  else ⟨(g e.val.2, g e.val.1), lt_of_le_of_ne (not_lt.mp h) (fun heq =>
    ne_of_lt e.property (g.injective heq.symm))⟩

lemma mapPair_injective {n : ℕ} (g : Fin 6 ↪ Fin n) : Function.Injective (mapPair g) := by
  intro e₁ e₂ heq
  have hv := congrArg Subtype.val heq
  unfold mapPair at hv
  split_ifs at hv with h1 h2
  · exact Subtype.ext (Prod.ext (g.injective (congrArg Prod.fst hv)) (g.injective (congrArg Prod.snd hv)))
  · exfalso
    have h1' : e₁.val.1 = e₂.val.2 := g.injective (congrArg Prod.fst hv)
    have h2' : e₁.val.2 = e₂.val.1 := g.injective (congrArg Prod.snd hv)
    exact lt_asymm e₁.property (h1' ▸ h2' ▸ e₂.property)
  · exfalso
    have h1' : e₁.val.2 = e₂.val.1 := g.injective (congrArg Prod.fst hv)
    have h2' : e₁.val.1 = e₂.val.2 := g.injective (congrArg Prod.snd hv)
    exact lt_asymm e₁.property (h1' ▸ h2' ▸ e₂.property)
  · exact Subtype.ext (Prod.ext (g.injective (congrArg Prod.snd hv)) (g.injective (congrArg Prod.fst hv)))

lemma sampleGraph_comap_adj_iff {m n Q : ℕ} (p : Fin m → Fin m → ℕ) (hp_sym : ∀ i j, p i j = p j i)
    (partOf : Fin n → Fin m) (ω : UpperPair n → Fin Q) (g : Fin 6 ↪ Fin n) (e : UpperPair 6) :
    ((sampleGraph p hp_sym partOf ω).comap g).Adj e.val.1 e.val.2 ↔
      (ω (mapPair g e)).val < p (partOf (g e.val.1)) (partOf (g e.val.2)) := by
  simp only [SimpleGraph.comap_adj, sampleGraph]
  have hne : g e.val.1 ≠ g e.val.2 := fun h => ne_of_lt e.property (g.injective h)
  constructor
  · rintro ⟨_, hlt⟩
    unfold mapPair
    by_cases h : g e.val.1 < g e.val.2
    · simp only [h, ↓reduceDIte] at hlt ⊢; exact hlt
    · simp only [h, ↓reduceDIte] at hlt ⊢; rwa [hp_sym]
  · intro hlt
    refine ⟨hne, ?_⟩
    unfold mapPair at hlt
    by_cases h : g e.val.1 < g e.val.2
    · simp only [h, ↓reduceDIte] at hlt ⊢; exact hlt
    · simp only [h, ↓reduceDIte] at hlt ⊢; rwa [hp_sym]

lemma card_filter_lt_fin {Q k : ℕ} (hk : k ≤ Q) :
    Fintype.card { x : Fin Q // x.val < k } = k := by
  rw [Fintype.card_subtype]
  rw [← Finset.card_range k]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x₁ _ x₂ _ h; exact Fin.ext h
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨⟨j, lt_of_lt_of_le hj hk⟩, by simp [hj], rfl⟩

lemma card_filter_ge_fin {Q k : ℕ} (hk : k ≤ Q) :
    Fintype.card { x : Fin Q // k ≤ x.val } = Q - k := by
  have hsum : Fintype.card { x : Fin Q // x.val < k } + Fintype.card { x : Fin Q // k ≤ x.val } = Q := by
    rw [← Fintype.card_sum]
    have e : { x : Fin Q // x.val < k } ⊕ { x : Fin Q // k ≤ x.val } ≃ Fin Q :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun x => if h : x.val < k then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, not_lt.mp h⟩
        left_inv := fun s => by
          rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
          · simp [hx]
          · simp [not_lt.mpr hx]
        right_inv := fun x => by dsimp only; split_ifs <;> rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [card_filter_lt_fin hk] at hsum
  omega

open Classical in
theorem card_sampleGraph_comap_eq {m n Q : ℕ} (p : Fin m → Fin m → ℕ)
    (hp_sym : ∀ i j, p i j = p j i) (hp_le : ∀ i j, p i j ≤ Q)
    (partOf : Fin n → Fin m) (g : Fin 6 ↪ Fin n) (H' : SimpleGraph (Fin 6))
    (_hn : 15 ≤ Fintype.card (UpperPair n)) :
    Fintype.card { ω : UpperPair n → Fin Q // (sampleGraph p hp_sym partOf ω).comap g = H' } =
      edgeWtNat p Q H' (partOf ∘ g) * Q ^ (Fintype.card (UpperPair n) - 15) := by
  let R : Finset (UpperPair n) := Finset.univ.image (mapPair g)
  have hRcard : R.card = 15 := by
    rw [Finset.card_image_of_injective _ (mapPair_injective g), Finset.card_univ, card_upperPair_six]
  have hiff : ∀ ω : UpperPair n → Fin Q,
      (sampleGraph p hp_sym partOf ω).comap g = H' ↔
      ∀ e : UpperPair 6,
        if H'.Adj e.val.1 e.val.2 then (ω (mapPair g e)).val < p (partOf (g e.val.1)) (partOf (g e.val.2))
        else p (partOf (g e.val.1)) (partOf (g e.val.2)) ≤ (ω (mapPair g e)).val := by
    intro ω
    constructor
    · intro heq e
      have hadj := congrArg (fun G : SimpleGraph (Fin 6) => G.Adj e.val.1 e.val.2) heq
      rw [sampleGraph_comap_adj_iff] at hadj
      split_ifs with h
      · exact (eq_iff_iff.mp hadj).mpr h
      · exact not_lt.mp (fun hlt => h ((eq_iff_iff.mp hadj).mp hlt))
    · intro h
      ext u v
      rcases lt_trichotomy u v with huv | rfl | huv
      · have h1 := h ⟨(u, v), huv⟩
        have hadj := sampleGraph_comap_adj_iff p hp_sym partOf ω g ⟨(u, v), huv⟩
        dsimp only at h1 hadj
        rw [hadj]
        split_ifs at h1 with ha
        · exact iff_of_true h1 ha
        · exact iff_of_false (not_lt_of_ge h1) ha
      · simp
      · have h1 := h ⟨(v, u), huv⟩
        rw [SimpleGraph.adj_comm _ u v, SimpleGraph.adj_comm H' u v]
        have hadj := sampleGraph_comap_adj_iff p hp_sym partOf ω g ⟨(v, u), huv⟩
        dsimp only at h1 hadj
        rw [hadj]
        split_ifs at h1 with ha
        · exact iff_of_true h1 ha
        · exact iff_of_false (not_lt_of_ge h1) ha
  let P (e : UpperPair 6) (x : Fin Q) : Prop :=
    if H'.Adj e.val.1 e.val.2 then x.val < p (partOf (g e.val.1)) (partOf (g e.val.2))
    else p (partOf (g e.val.1)) (partOf (g e.val.2)) ≤ x.val
  let invR (e' : UpperPair n) (he' : e' ∈ R) : { e : UpperPair 6 // mapPair g e = e' } :=
    ⟨Classical.choose (Finset.mem_image.mp he'), (Classical.choose_spec (Finset.mem_image.mp he')).2⟩
  have hinvR : ∀ (e : UpperPair 6) (he' : mapPair g e ∈ R), (invR (mapPair g e) he').1 = e :=
    fun e he' => mapPair_injective g (invR (mapPair g e) he').2
  let equiv : { ω : UpperPair n → Fin Q // (sampleGraph p hp_sym partOf ω).comap g = H' } ≃
      (Π e : UpperPair 6, { x : Fin Q // P e x }) ×
        ({ e' : UpperPair n // e' ∉ R } → Fin Q) :=
    { toFun := fun ⟨ω, hω⟩ =>
        (fun e => ⟨ω (mapPair g e), (hiff ω).mp hω e⟩, fun ⟨e', _⟩ => ω e')
      invFun := fun ⟨φ₁, φ₂⟩ =>
        ⟨fun e' => if he' : e' ∈ R then (φ₁ (invR e' he').1).1 else φ₂ ⟨e', he'⟩,
          (hiff _).mpr (fun e => by
            have he' : mapPair g e ∈ R := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
            simp only [he', ↓reduceDIte]
            rw [hinvR e he']
            exact (φ₁ e).2)⟩
      left_inv := fun ⟨ω, _⟩ => by
        apply Subtype.ext
        funext e'
        by_cases he' : e' ∈ R
        · simp only [he', ↓reduceDIte]
          rw [(invR e' he').2]
        · simp only [he', ↓reduceDIte]
      right_inv := fun ⟨φ₁, φ₂⟩ => by
        apply Prod.ext
        · funext e
          apply Subtype.ext
          have he' : mapPair g e ∈ R := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
          simp only [he', ↓reduceDIte]
          rw [hinvR e he']
        · funext ⟨e', he'⟩
          simp only [he', ↓reduceDIte] }
  rw [Fintype.card_congr equiv, Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_fin]
  have hA : (∏ e : UpperPair 6, Fintype.card { x : Fin Q // P e x }) =
      edgeWtNat p Q H' (partOf ∘ g) := by
    unfold edgeWtNat
    refine Finset.prod_congr rfl (fun e _ => ?_)
    dsimp only [Function.comp_apply]
    by_cases ha : H'.Adj e.val.1 e.val.2
    · simp only [ha, ↓reduceIte]
      exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp [P, ha]))).trans
        (card_filter_lt_fin (hp_le _ _))
    · simp only [ha, ↓reduceIte]
      exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp [P, ha]))).trans
        (card_filter_ge_fin (hp_le _ _))
  have hB : Fintype.card { e' : UpperPair n // e' ∉ R } = Fintype.card (UpperPair n) - 15 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun e' : UpperPair n => e' ∉ R) = Finset.univ \ R := by
      ext e'; simp
    have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (UpperPair n)) R
    have hinter : (Finset.univ : Finset (UpperPair n)) ∩ R = R := by ext e'; simp
    rw [hfilt]
    rw [hinter, Finset.card_univ, hRcard] at hsdiff
    omega
  rw [hA, hB]

open Classical in
theorem sum_comap_le_inducedCount {n : ℕ} (H : SimpleGraph (Fin 6)) (G : SimpleGraph (Fin n)) :
    ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter
      (fun (g : Fin 6 ↪ Fin n) => ∃ σ : Equiv.Perm (Fin 6), G.comap (g : Fin 6 → Fin n) = H.comap (σ : Fin 6 → Fin 6))).card ≤
      720 * inducedCount H G := by
  classical
  let S_good : Finset (Finset (Fin n)) :=
    (Finset.powersetCard 6 (Finset.univ : Finset (Fin n))).filter
      (fun S => Nonempty (H ≃g G.induce (S : Set (Fin n))))
  have hmaps : ∀ g ∈ (Finset.univ : Finset (Fin 6 ↪ Fin n)).filter
      (fun (g : Fin 6 ↪ Fin n) => ∃ σ : Equiv.Perm (Fin 6), G.comap (g : Fin 6 → Fin n) = H.comap (σ : Fin 6 → Fin 6)),
      Finset.univ.image (g : Fin 6 → Fin n) ∈ S_good := by
    intro g hg
    obtain ⟨σ, hσ⟩ := (Finset.mem_filter.mp hg).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
    · have hmem : ∀ y : (Finset.univ.image (g : Fin 6 → Fin n) : Set (Fin n)),
          ∃ i : Fin 6, g i = y.1 := fun y =>
        let ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        ⟨i, hi⟩
      let e_set : Fin 6 ≃ (Finset.univ.image (g : Fin 6 → Fin n) : Set (Fin n)) :=
        { toFun := fun i => ⟨g i, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
          invFun := fun y => Classical.choose (hmem y)
          left_inv := fun i => g.injective (Classical.choose_spec (hmem _))
          right_inv := fun y => Subtype.ext (Classical.choose_spec (hmem y)) }
      refine ⟨(σ.symm.trans e_set : Fin 6 ≃ (Finset.univ.image (g : Fin 6 → Fin n) : Set (Fin n))), ?_⟩
      intro u v
      have hadj := congrArg (fun G' : SimpleGraph (Fin 6) => G'.Adj (σ.symm u) (σ.symm v)) hσ
      simp only [SimpleGraph.comap_adj, Equiv.apply_symm_apply] at hadj
      exact eq_iff_iff.mp hadj
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  simp_rw [Finset.filter_filter]
  have hbound : ∀ S ∈ S_good,
      ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter
        (fun (g : Fin 6 ↪ Fin n) => (∃ σ : Equiv.Perm (Fin 6), G.comap (g : Fin 6 → Fin n) = H.comap (σ : Fin 6 → Fin 6)) ∧
          Finset.univ.image (g : Fin 6 → Fin n) = S)).card ≤ 720 := by
    intro S hS
    have hScard : S.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    let F := (Finset.univ : Finset (Fin 6 ↪ Fin n)).filter (fun (g : Fin 6 ↪ Fin n) => Finset.univ.image (g : Fin 6 → Fin n) = S)
    have hsub : ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter
        (fun (g : Fin 6 ↪ Fin n) => (∃ σ : Equiv.Perm (Fin 6), G.comap (g : Fin 6 → Fin n) = H.comap (σ : Fin 6 → Fin 6)) ∧
          Finset.univ.image (g : Fin 6 → Fin n) = S)) ⊆ F := by
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hg ⊢
      exact hg.2
    refine (Finset.card_le_card hsub).trans ?_
    have hmemF : ∀ (g : F) (y : S), ∃ i : Fin 6, g.1 i = y.1 := by
      intro g y
      have himg : Finset.univ.image (g.1 : Fin 6 → Fin n) = S := (Finset.mem_filter.mp g.2).2
      have hy : y.1 ∈ Finset.univ.image (g.1 : Fin 6 → Fin n) := by
        rw [himg]; exact y.2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      exact ⟨i, hi⟩
    have htoF : ∀ (g : F) (i : Fin 6), g.1 i ∈ S := by
      intro g i
      rw [← (Finset.mem_filter.mp g.2).2]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hinj : Function.Injective (fun (g : F) =>
        ({ toFun := fun i => ⟨g.1 i, htoF g i⟩
           invFun := fun y => Classical.choose (hmemF g y)
           left_inv := fun i => g.1.injective (Classical.choose_spec (hmemF g _))
           right_inv := fun y => Subtype.ext (Classical.choose_spec (hmemF g y)) } :
          Fin 6 ≃ S)) := by
      intro g₁ g₂ h
      apply Subtype.ext
      apply Function.Embedding.ext
      intro i
      exact congrArg (fun φ : Fin 6 ≃ S => (φ i).1) h
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe] at hcard
    refine hcard.trans_eq ?_
    have hScard' : Fintype.card S = Fintype.card (Fin 6) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hScard
    let eS : S ≃ Fin 6 := Fintype.equivOfCardEq hScard'
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin 6)) eS)]
    exact card_perm_six
  refine (Finset.sum_le_sum hbound).trans_eq ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- Weight sum of a sparse witness block list. -/
def witnessWeightSum {m : ℕ} (a : Fin m → ℕ) (p : Fin m → Fin m → ℕ) (Q : ℕ)
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (blocks : List ((Fin 6 → Fin m) × List (Equiv.Perm (Fin 6)))) : ℕ :=
  (blocks.map (fun b =>
    multCoeff b.1 * (∏ j : Fin 6, a (b.1 j)) *
      (b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum)).sum

open Classical in
/-- Finite-ensemble pigeonhole: for any `p, Q, pOf`, there exists `ω` realizing at least the average
`isoOrbitSum` over all 6-vertex embeddings. -/
theorem ensemble_expectation_exists
    (H : SimpleGraph (Fin 6)) {m n Q : ℕ} (p : Fin m → Fin m → ℕ)
    (hp_sym : ∀ i j, p i j = p j i) (hQ : 0 < Q) (hp_le : ∀ i j, p i j ≤ Q)
    (pOf : Fin n → Fin m) (hup15 : 15 ≤ Fintype.card (UpperPair n)) :
    ∃ ω : UpperPair n → Fin Q,
      ∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g) ≤
        720 * Q ^ 15 * inducedCount H (sampleGraph p hp_sym pOf ω) := by
  let orbitH : Finset (SimpleGraph (Fin 6)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin 6))).image (fun σ : Equiv.Perm (Fin 6) => H.comap (σ : Fin 6 → Fin 6))
  have hsum_ω : ∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g) * Q ^ (Fintype.card (UpperPair n) - 15) ≤
      ∑ ω : UpperPair n → Fin Q, 720 * inducedCount H (sampleGraph p hp_sym pOf ω) := by
    have h1 : ∀ g : Fin 6 ↪ Fin n,
        isoOrbitSum p Q H (pOf ∘ g) * Q ^ (Fintype.card (UpperPair n) - 15) =
        ∑ H' ∈ orbitH, ((Finset.univ : Finset (UpperPair n → Fin Q)).filter
          (fun ω => (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H')).card := by
      intro g
      unfold isoOrbitSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun H' _ => ?_)
      rw [← Fintype.card_subtype]
      exact (card_sampleGraph_comap_eq p hp_sym hp_le pOf g H' hup15).symm
    simp_rw [h1]
    have h2 : ∑ g : Fin 6 ↪ Fin n, ∑ H' ∈ orbitH,
        ((Finset.univ : Finset (UpperPair n → Fin Q)).filter
          (fun ω => (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H')).card =
        ∑ ω : UpperPair n → Fin Q, ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter
          (fun (g : Fin 6 ↪ Fin n) => ∃ σ : Equiv.Perm (Fin 6),
            (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H.comap (σ : Fin 6 → Fin 6))).card := by
      calc ∑ g : Fin 6 ↪ Fin n, ∑ H' ∈ orbitH,
            ((Finset.univ : Finset (UpperPair n → Fin Q)).filter
              (fun ω => (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H')).card
          = ∑ g : Fin 6 ↪ Fin n, ∑ H' ∈ orbitH, ∑ ω : UpperPair n → Fin Q,
              if (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H' then 1 else 0 := by
            simp_rw [Finset.card_filter]
        _ = ∑ g : Fin 6 ↪ Fin n, ∑ ω : UpperPair n → Fin Q, ∑ H' ∈ orbitH,
              if (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H' then 1 else 0 := by
            refine Finset.sum_congr rfl (fun g _ => Finset.sum_comm)
        _ = ∑ ω : UpperPair n → Fin Q, ∑ g : Fin 6 ↪ Fin n, ∑ H' ∈ orbitH,
              if (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H' then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ ω : UpperPair n → Fin Q, ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter
              (fun (g : Fin 6 ↪ Fin n) => ∃ σ : Equiv.Perm (Fin 6),
                (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H.comap (σ : Fin 6 → Fin 6))).card := by
            refine Finset.sum_congr rfl (fun ω _ => ?_)
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl (fun g _ => ?_)
            have huniq : (∑ H' ∈ orbitH, if (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H' then 1 else 0) =
                if (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) ∈ orbitH then 1 else 0 := by
              simp_rw [@eq_comm _ ((sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n))]
              rw [Finset.sum_ite_eq']
            rw [huniq]
            by_cases hm1 : (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) ∈ orbitH <;>
              by_cases hm2 : ∃ σ : Equiv.Perm (Fin 6),
                (sampleGraph p hp_sym pOf ω).comap (g : Fin 6 → Fin n) = H.comap (σ : Fin 6 → Fin 6)
            · simp only [hm1, hm2, ↓reduceIte]
            · exfalso
              obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm1
              exact hm2 ⟨σ, hσ.symm⟩
            · exfalso
              obtain ⟨σ, hσ⟩ := hm2
              exact hm1 (Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, hσ.symm⟩)
            · simp only [hm1, hm2, ↓reduceIte]
    rw [h2]
    exact Finset.sum_le_sum (fun ω _ => sum_comap_le_inducedCount H (sampleGraph p hp_sym pOf ω))
  by_contra hno
  push Not at hno
  have hcardΩ : (Finset.univ : Finset (UpperPair n → Fin Q)).card = Q ^ Fintype.card (UpperPair n) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hne_Ω : (Finset.univ : Finset (UpperPair n → Fin Q)).Nonempty :=
    ⟨fun _ => ⟨0, hQ⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ ω : UpperPair n → Fin Q, 720 * Q ^ 15 * inducedCount H (sampleGraph p hp_sym pOf ω) <
      Q ^ Fintype.card (UpperPair n) * (∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g)) := by
    have := Finset.sum_lt_sum_of_nonempty hne_Ω (fun ω _ => hno ω)
    rwa [Finset.sum_const, smul_eq_mul, hcardΩ] at this
  have hmul_lt := Nat.mul_lt_mul_of_pos_left hsum_lt (pow_pos hQ (Fintype.card (UpperPair n) - 15))
  have hpow : Q ^ (Fintype.card (UpperPair n) - 15) * Q ^ 15 = Q ^ Fintype.card (UpperPair n) := by
    rw [← pow_add, Nat.sub_add_cancel hup15]
  have hleft : Q ^ (Fintype.card (UpperPair n) - 15) *
      (∑ ω : UpperPair n → Fin Q, 720 * Q ^ 15 * inducedCount H (sampleGraph p hp_sym pOf ω)) =
      Q ^ Fintype.card (UpperPair n) *
      (∑ ω : UpperPair n → Fin Q, 720 * inducedCount H (sampleGraph p hp_sym pOf ω)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    calc Q ^ (Fintype.card (UpperPair n) - 15) * (720 * Q ^ 15 * inducedCount H _)
        = (Q ^ (Fintype.card (UpperPair n) - 15) * Q ^ 15) * (720 * inducedCount H _) := by ring
      _ = Q ^ Fintype.card (UpperPair n) * (720 * inducedCount H _) := by rw [hpow]
  have hright : Q ^ (Fintype.card (UpperPair n) - 15) *
      (Q ^ Fintype.card (UpperPair n) * (∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g))) =
      Q ^ Fintype.card (UpperPair n) *
      (∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g) * Q ^ (Fintype.card (UpperPair n) - 15)) := by
    rw [← mul_assoc, mul_comm (Q ^ (Fintype.card (UpperPair n) - 15)), mul_assoc, Finset.mul_sum]
    apply congrArg (Q ^ Fintype.card (UpperPair n) * ·)
    exact Finset.sum_congr rfl (fun g _ => mul_comm _ _)
  rw [hleft, hright] at hmul_lt
  exact not_le_of_gt (Nat.lt_of_mul_lt_mul_left hmul_lt) hsum_ω

private lemma nodup_map_inj {α β : Type*} {f : α → β} {l : List α} (h : (l.map f).Nodup) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro x hx y hy hxy
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (hxy ▸ List.mem_map_of_mem hy') h.1
    · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx') h.1
    · exact ih h.2 x hx' y hy' hxy

private lemma prod_nonneg_and_le_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hle_a : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    obtain ⟨h0, hle⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg hfa h0, mul_le_mul hle_a hle h0 (hfa.trans hle_a)⟩

open Classical in
/-- Lower bound on `∑ g, isoOrbitSum p Q H (pOf ∘ g)` by sparse monotone witness blocks. -/
theorem blocks_sum_le_isoOrbitSum
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    {m n q : ℕ} (a : Fin m → ℕ) (p : Fin m → Fin m → ℕ)
    (hp_sym : ∀ i j, p i j = p j i) (Q : ℕ)
    (pOf : Fin n → Fin m)
    (hpart_ge : ∀ i : Fin m, q * a i ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => pOf v = i)).card)
    (blocks : List ((Fin 6 → Fin m) × List (Equiv.Perm (Fin 6))))
    (hmono : ∀ b ∈ blocks, Monotone b.1)
    (hfnodup : (blocks.map Prod.fst).Nodup)
    (hbnodup : ∀ b ∈ blocks, (b.2.map (relabelBits H)).Nodup) :
    ∑ b ∈ blocks.toFinset,
        multCoeff b.1 * (∏ j : Fin 6, (q * a (b.1 j) - 5)) *
          (b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum ≤
      ∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g) := by
  have hdisj' : (blocks.toFinset : Set ((Fin 6 → Fin m) × List (Equiv.Perm (Fin 6)))).PairwiseDisjoint
      (fun b => orbitFinset b.1) := by
    intro b hb b' hb' hne
    apply orbitFinset_disjoint (hmono b (List.mem_toFinset.mp hb)) (hmono b' (List.mem_toFinset.mp hb'))
    intro heq
    apply hne
    have hinj : ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, b₁.1 = b₂.1 → b₁ = b₂ :=
      nodup_map_inj hfnodup
    exact hinj b (List.mem_toFinset.mp hb) b' (List.mem_toFinset.mp hb') heq
  have hsplit : ∑ b ∈ blocks.toFinset, ∑ f' ∈ orbitFinset b.1,
      ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter (fun (g : Fin 6 ↪ Fin n) => pOf ∘ (g : Fin 6 → Fin n) = f')).card *
        isoOrbitSum p Q H f' ≤
      ∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g) := by
    rw [← Finset.sum_biUnion hdisj']
    have hsub : (blocks.toFinset.biUnion (fun b => orbitFinset b.1)) ⊆ Finset.univ := Finset.subset_univ _
    refine (Finset.sum_le_sum_of_subset (f := fun f' =>
      ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter (fun (g : Fin 6 ↪ Fin n) => pOf ∘ (g : Fin 6 → Fin n) = f')).card *
        isoOrbitSum p Q H f') hsub).trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin 6 ↪ Fin n => pOf ∘ (g : Fin 6 → Fin n))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun f' _ => ?_)
    have hcongr : ∑ g ∈ Finset.univ.filter (fun (g : Fin 6 ↪ Fin n) => pOf ∘ (g : Fin 6 → Fin n) = f'),
        isoOrbitSum p Q H (pOf ∘ (g : Fin 6 → Fin n)) =
        ∑ _g ∈ Finset.univ.filter (fun (g : Fin 6 ↪ Fin n) => pOf ∘ (g : Fin 6 → Fin n) = f'),
        isoOrbitSum p Q H f' :=
      Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2])
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  refine le_trans ?_ hsplit
  refine Finset.sum_le_sum (fun b hb => ?_)
  have hb_mem := List.mem_toFinset.mp hb
  have hperm_le : (b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum ≤ isoOrbitSum p Q H b.1 := by
    have hnd : b.2.Nodup := List.Nodup.of_map _ (hbnodup b hb_mem)
    rw [← List.sum_toFinset _ hnd]
    let img := b.2.toFinset.image (fun σ : Equiv.Perm (Fin 6) => H.comap (σ : Fin 6 → Fin 6))
    have hinj_σ : Set.InjOn (fun σ : Equiv.Perm (Fin 6) => H.comap (σ : Fin 6 → Fin 6)) b.2.toFinset := by
      intro σ₁ hσ₁ σ₂ hσ₂ heq
      have hbits : relabelBits H σ₁ = relabelBits H σ₂ := by
        unfold relabelBits
        congr 1
        ext uv
        have hadj := congrArg (fun G' : SimpleGraph (Fin 6) => G'.Adj uv.1 uv.2) heq
        simpa [SimpleGraph.comap_adj, decide_eq_decide] using hadj
      exact nodup_map_inj (hbnodup b hb_mem)
        σ₁ (List.mem_toFinset.mp hσ₁) σ₂ (List.mem_toFinset.mp hσ₂) hbits
    have himg_eq : ∑ σ ∈ b.2.toFinset, edgeWtList p Q H σ b.1 = ∑ H' ∈ img, edgeWtNat p Q H' b.1 := by
      rw [Finset.sum_image hinj_σ]
      refine Finset.sum_congr rfl (fun σ _ => edgeWtList_eq_edgeWtNat p Q H σ b.1)
    rw [himg_eq]
    unfold isoOrbitSum
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_image (Finset.subset_univ _))
  have horbit_eq : ∀ f' ∈ orbitFinset b.1, isoOrbitSum p Q H f' = isoOrbitSum p Q H b.1 := by
    intro f' hf'
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hf'
    exact isoOrbitSum_comp p hp_sym Q H b.1 τ
  have hemb_ge : ∀ f' ∈ orbitFinset b.1,
      ∏ j : Fin 6, (q * a (b.1 j) - 5) ≤
        ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter (fun (g : Fin 6 ↪ Fin n) => pOf ∘ (g : Fin 6 → Fin n) = f')).card := by
    intro f' hf'
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hf'
    have hprod := prod_le_embCount pOf (b.1 ∘ τ)
    have hfilt : (Finset.univ : Finset (Fin 6 ↪ Fin n)).filter (fun g => ∀ j, pOf (g j) = (b.1 ∘ τ) j) =
        (Finset.univ : Finset (Fin 6 ↪ Fin n)).filter (fun (g : Fin 6 ↪ Fin n) => pOf ∘ (g : Fin 6 → Fin n) = b.1 ∘ τ) := by
      ext g; simp [funext_iff]
    rw [hfilt] at hprod
    refine le_trans ?_ hprod
    have hperm_prod : ∏ j : Fin 6, (q * a (b.1 j) - 5) = ∏ j : Fin 6, (q * a (b.1 (τ j)) - 5) := by
      symm
      exact Finset.prod_equiv τ (by simp) (fun _ _ => rfl)
    rw [hperm_prod]
    refine Finset.prod_le_prod (fun j _ => ?_)
    have hj5 : j.val ≤ 5 := Nat.lt_succ_iff.mp j.isLt
    exact Nat.le_trans (Nat.sub_le_sub_left hj5 _)
      (Nat.sub_le_sub_right (hpart_ge (b.1 (τ j))) _)
  calc multCoeff b.1 * (∏ j : Fin 6, (q * a (b.1 j) - 5)) *
          (b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum
      ≤ (orbitFinset b.1).card * (∏ j : Fin 6, (q * a (b.1 j) - 5)) * isoOrbitSum p Q H b.1 :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (multCoeff_le_card_orbitFinset b.1)) hperm_le
    _ = ∑ _f' ∈ orbitFinset b.1, (∏ j : Fin 6, (q * a (b.1 j) - 5)) * isoOrbitSum p Q H b.1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    _ ≤ ∑ f' ∈ orbitFinset b.1,
          ((Finset.univ : Finset (Fin 6 ↪ Fin n)).filter (fun (g : Fin 6 ↪ Fin n) => pOf ∘ (g : Fin 6 → Fin n) = f')).card *
            isoOrbitSum p Q H f' := by
        refine Finset.sum_le_sum (fun f' hf' => ?_)
        rw [horbit_eq f' hf']
        exact Nat.mul_le_mul_right _ (hemb_ge f' hf')

/-- Main graphon sampling theorem: any valid sparse rational witness gives a pure-kernel
lower bound on `inducibility H`. -/
theorem graphon_witness_le_inducibility
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) (p : Fin m → Fin m → ℕ)
    (hp_sym : ∀ i j, p i j = p j i) (Q : ℕ) (hQ : 0 < Q) (hp_le : ∀ i j, p i j ≤ Q)
    (blocks : List ((Fin 6 → Fin m) × List (Equiv.Perm (Fin 6))))
    (hmono : ∀ b ∈ blocks, Monotone b.1)
    (hfnodup : (blocks.map Prod.fst).Nodup)
    (hbnodup : ∀ b ∈ blocks, (b.2.map (relabelBits H)).Nodup) :
    (witnessWeightSum a p Q H blocks : ℝ) /
      (((∑ i : Fin m, a i : ℕ) : ℝ) ^ 6 * (Q : ℝ) ^ 15) ≤ inducibility H := by
  let D : ℕ := ∑ i : Fin m, a i
  by_cases hD : D = 0
  · have hD' : (∑ i : Fin m, a i : ℕ) = 0 := hD
    simp only [hD', Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, div_zero]
    unfold inducibility
    exact Filter.le_liminf_of_le
      (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1, Filter.eventually_atTop.mpr
        ⟨0, fun n _ => maxInducedDensity_le_one H n⟩⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun n _ => maxInducedDensity_nonneg H n⟩)
  have hD_pos : 0 < D := Nat.pos_of_ne_zero hD
  let C : ℝ := (witnessWeightSum a p Q H blocks : ℝ) / ((D : ℝ) ^ 6 * (Q : ℝ) ^ 15)
  by_cases hW : witnessWeightSum a p Q H blocks = 0
  · have hC : C = 0 := by simp [C, hW]
    change C ≤ inducibility H
    rw [hC]
    unfold inducibility
    exact Filter.le_liminf_of_le
      (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨1, Filter.eventually_atTop.mpr
        ⟨0, fun n _ => maxInducedDensity_le_one H n⟩⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun n _ => maxInducedDensity_nonneg H n⟩)
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  apply le_inducibility_of_eventually H C
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (12 * C))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_eps : 6 * δ * C ≤ ε := by
    have h1 : δ ≤ ε / (12 * C) := min_le_right _ _
    have h2 : 6 * δ * C ≤ 6 * (ε / (12 * C)) * C := by gcongr
    have h3 : 6 * (ε / (12 * C)) * C = ε / 2 := by field_simp; ring
    linarith
  let amax : ℕ := Finset.univ.sup a
  let N : ℕ := max 6 (D * (6 + Nat.ceil ((D : ℝ) * ((amax : ℝ) + 5) / δ) + 1))
  refine ⟨N, fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hup15 : 15 ≤ Fintype.card (UpperPair n) := by
    rw [← card_upperPair_six]
    refine Fintype.card_le_of_injective
      (fun e => ⟨(⟨e.val.1.val, lt_of_lt_of_le e.val.1.isLt hn6⟩,
        ⟨e.val.2.val, lt_of_lt_of_le e.val.2.isLt hn6⟩), e.property⟩) ?_
    intro e₁ e₂ h
    ext1; ext1
    · exact Fin.ext (Fin.mk.inj (congrArg (fun x => x.val.1) h))
    · exact Fin.ext (Fin.mk.inj (congrArg (fun x => x.val.2) h))
  let q : ℕ := n / D
  have hDq : D * q ≤ n := Nat.mul_div_le n D
  let pOf : Fin n → Fin m := partOf hm a q n
  have hpart_ge : ∀ i : Fin m, q * a i ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => pOf v = i)).card :=
    part_card_ge hm a q n hDq
  obtain ⟨ω, hω⟩ := ensemble_expectation_exists H p hp_sym hQ hp_le pOf hup15
  refine ⟨sampleGraph p hp_sym pOf ω, ?_⟩
  have hblock_sum := blocks_sum_le_isoOrbitSum H a p hp_sym Q pOf hpart_ge blocks hmono hfnodup hbnodup
  have hnD : D * (6 + Nat.ceil ((D : ℝ) * ((amax : ℝ) + 5) / δ) + 1) ≤ n :=
    le_trans (le_max_right _ _) hn
  have hq_ge : 6 + Nat.ceil ((D : ℝ) * ((amax : ℝ) + 5) / δ) + 1 ≤ q :=
    (Nat.le_div_iff_mul_le hD_pos).mpr (by nlinarith)
  have hq6 : 6 ≤ q := by omega
  have hfactor : ∀ (i : Fin m), 0 < a i →
      (a i : ℝ) * ((n : ℝ) / (D : ℝ)) * (1 - δ) ≤ ((q * a i - 5 : ℕ) : ℝ) := by
    intro i ha_pos
    have ha1 : 1 ≤ a i := ha_pos
    have hqa5 : 5 ≤ q * a i := by nlinarith
    rw [Nat.cast_sub hqa5, Nat.cast_mul, Nat.cast_ofNat]
    have hq_lb : (n : ℝ) / (D : ℝ) - 1 ≤ (q : ℝ) := by
      have hlt : n < D * (q + 1) := by
        rw [mul_add, mul_one, mul_comm D q]
        exact Nat.lt_div_mul_add hD_pos
      have hlt' : (n : ℝ) < (D : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hlt
      rw [div_sub_one (by exact_mod_cast hD_pos.ne')]
      rw [div_le_iff₀ (by exact_mod_cast hD_pos)]
      linarith
    have hamax_le : (a i : ℝ) ≤ (amax : ℝ) := by
      exact_mod_cast Finset.le_sup (f := a) (Finset.mem_univ i)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hn6
    have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hceil_r : (D : ℝ) * ((amax : ℝ) + 5) / δ ≤ (q : ℝ) - 6 := by
      have h1 : (Nat.ceil ((D : ℝ) * ((amax : ℝ) + 5) / δ) : ℝ) ≤ (q : ℝ) - 6 := by
        have hnat : Nat.ceil ((D : ℝ) * ((amax : ℝ) + 5) / δ) + 6 ≤ q := by omega
        have hnat' : (Nat.ceil ((D : ℝ) * ((amax : ℝ) + 5) / δ) : ℝ) + 6 ≤ (q : ℝ) := by
          exact_mod_cast hnat
        linarith
      exact (Nat.le_ceil _).trans h1
    have hbound : (D : ℝ) * ((a i : ℝ) + 5) ≤ δ * (n : ℝ) := by
      have hnq : (D : ℝ) * ((q : ℝ) - 6) ≤ (n : ℝ) := by
        have : (D : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hDq
        linarith
      have h1 : (D : ℝ) * ((amax : ℝ) + 5) ≤ ((q : ℝ) - 6) * δ := (div_le_iff₀ hδ_pos).mp hceil_r
      have h2 : (D : ℝ) * ((a i : ℝ) + 5) ≤ (D : ℝ) * ((amax : ℝ) + 5) := by gcongr
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      have hq0 : 0 ≤ (q : ℝ) - 6 := by
        have : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq6
        linarith
      have h3 : ((q : ℝ) - 6) * δ ≤ (D : ℝ) * ((q : ℝ) - 6) * δ := by
        calc ((q : ℝ) - 6) * δ = 1 * (((q : ℝ) - 6) * δ) := (one_mul _).symm
          _ ≤ (D : ℝ) * (((q : ℝ) - 6) * δ) := mul_le_mul_of_nonneg_right hD1 (mul_nonneg hq0 hδ_pos.le)
          _ = (D : ℝ) * ((q : ℝ) - 6) * δ := (mul_assoc _ _ _).symm
      have h4 : (D : ℝ) * ((q : ℝ) - 6) * δ ≤ (n : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hnq hδ_pos.le
      linarith
    have hdiv : (a i : ℝ) + 5 ≤ δ * ((n : ℝ) / (D : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hD_r]
      linarith
    have h3 : (a i : ℝ) + 5 ≤ δ * (a i : ℝ) * ((n : ℝ) / (D : ℝ)) := by
      have : δ * ((n : ℝ) / (D : ℝ)) ≤ δ * (a i : ℝ) * ((n : ℝ) / (D : ℝ)) := by
        nlinarith [show (1 : ℝ) ≤ (a i : ℝ) from by exact_mod_cast ha1,
          div_nonneg hn_pos.le hD_r.le]
      linarith
    nlinarith [show (1 : ℝ) ≤ (a i : ℝ) from by exact_mod_cast ha1]
  have hblocks : (witnessWeightSum a p Q H blocks : ℝ) * ((n : ℝ) / (D : ℝ)) ^ 6 * (1 - δ) ^ 6 ≤
      ((∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g) : ℕ) : ℝ) := by
    have hcast : (witnessWeightSum a p Q H blocks : ℝ) * ((n : ℝ) / (D : ℝ)) ^ 6 * (1 - δ) ^ 6 ≤
        ((∑ b ∈ blocks.toFinset,
          multCoeff b.1 * (∏ j : Fin 6, (q * a (b.1 j) - 5)) *
            (b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum : ℕ) : ℝ) := by
      unfold witnessWeightSum
      have hfnodup_blocks : blocks.Nodup := List.Nodup.of_map Prod.fst hfnodup
      rw [← List.sum_toFinset _ hfnodup_blocks]
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum (fun b _ => ?_)
      by_cases hprod0 : (∏ j : Fin 6, a (b.1 j)) = 0
      · have hprod0_r : (∏ j : Fin 6, (a (b.1 j) : ℝ)) = 0 := by exact_mod_cast hprod0
        rw [hprod0_r, mul_zero, zero_mul, zero_mul, zero_mul]
        exact mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _)
            (prod_nonneg_and_le_real _ _ _ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => le_rfl)).1)
          (Nat.cast_nonneg _)
      · have hall_pos : ∀ j : Fin 6, 0 < a (b.1 j) := by
          intro j
          by_contra h0
          apply hprod0
          exact Finset.prod_eq_zero (Finset.mem_univ j) (Nat.eq_zero_of_not_pos h0)
        have hprod_le : (∏ j : Fin 6, (a (b.1 j) : ℝ)) * ((n : ℝ) / (D : ℝ)) ^ 6 * (1 - δ) ^ 6 ≤
            ∏ j : Fin 6, ((q * a (b.1 j) - 5 : ℕ) : ℝ) := by
          have h01 : 0 ≤ 1 - δ := by linarith [min_le_left (1 / 2 : ℝ) (ε / (12 * C))]
          have h6 : ((n : ℝ) / (D : ℝ)) ^ 6 * (1 - δ) ^ 6 =
              ∏ _j : Fin 6, (((n : ℝ) / (D : ℝ)) * (1 - δ)) := by
            simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
          rw [mul_assoc, h6, ← Finset.prod_mul_distrib]
          refine (prod_nonneg_and_le_real Finset.univ _ _ (fun j _ => by positivity) (fun j _ => ?_)).2
          rw [← mul_assoc]
          exact hfactor (b.1 j) (hall_pos j)
        calc (multCoeff b.1 : ℝ) * (∏ j : Fin 6, (a (b.1 j) : ℝ)) *
              ((b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum : ℝ) *
              ((n : ℝ) / (D : ℝ)) ^ 6 * (1 - δ) ^ 6
            = (multCoeff b.1 : ℝ) * ((∏ j : Fin 6, (a (b.1 j) : ℝ)) * ((n : ℝ) / (D : ℝ)) ^ 6 * (1 - δ) ^ 6) *
              ((b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum : ℝ) := by ring
          _ ≤ (multCoeff b.1 : ℝ) * (∏ j : Fin 6, ((q * a (b.1 j) - 5 : ℕ) : ℝ)) *
              ((b.2.map (fun σ => edgeWtList p Q H σ b.1)).sum : ℝ) := by gcongr
    exact hcast.trans (by exact_mod_cast hblock_sum)
  have hchoose_le : (720 : ℝ) * (Nat.choose n 6 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have hnat : 720 * Nat.choose n 6 ≤ n ^ 6 := by
      rw [show (720 : ℕ) = Nat.factorial 6 from rfl, mul_comm, Nat.choose_eq_descFactorial_div_factorial]
      rw [Nat.div_mul_cancel (Nat.factorial_dvd_descFactorial n 6)]
      exact Nat.descFactorial_le_pow n 6
    exact_mod_cast hnat
  have hchoose_pos : (0 : ℝ) < (Nat.choose n 6 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn6
  have hω_real : ((∑ g : Fin 6 ↪ Fin n, isoOrbitSum p Q H (pOf ∘ g) : ℕ) : ℝ) ≤
      720 * (Q : ℝ) ^ 15 * (inducedCount H (sampleGraph p hp_sym pOf ω) : ℝ) := by
    exact_mod_cast hω
  have hdens : C * (1 - δ) ^ 6 ≤ inducedDensity H (sampleGraph p hp_sym pOf ω) := by
    unfold inducedDensity
    rw [le_div_iff₀ hchoose_pos]
    have hQ15 : (0 : ℝ) < (Q : ℝ) ^ 15 := by positivity
    have hD6 : (0 : ℝ) < (D : ℝ) ^ 6 := by positivity
    have h1 : C * (1 - δ) ^ 6 * (n : ℝ) ^ 6 =
        ((witnessWeightSum a p Q H blocks : ℝ) * ((n : ℝ) / (D : ℝ)) ^ 6 * (1 - δ) ^ 6) / (Q : ℝ) ^ 15 := by
      dsimp [C]
      field_simp
    have h2 : ((witnessWeightSum a p Q H blocks : ℝ) * ((n : ℝ) / (D : ℝ)) ^ 6 * (1 - δ) ^ 6) / (Q : ℝ) ^ 15 ≤
        720 * (inducedCount H (sampleGraph p hp_sym pOf ω) : ℝ) := by
      rw [div_le_iff₀ hQ15]
      exact hblocks.trans (hω_real.trans_eq (by ring))
    have h01 : 0 ≤ 1 - δ := by linarith [min_le_left (1 / 2 : ℝ) (ε / (12 * C))]
    have h3 : C * (1 - δ) ^ 6 * ((720 : ℝ) * (Nat.choose n 6 : ℝ)) ≤ C * (1 - δ) ^ 6 * (n : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_left hchoose_le (mul_nonneg hC_pos.le (pow_nonneg h01 6))
    have h4 : C * (1 - δ) ^ 6 * ((720 : ℝ) * (Nat.choose n 6 : ℝ)) ≤
        720 * (inducedCount H (sampleGraph p hp_sym pOf ω) : ℝ) :=
      h3.trans (h1.symm ▸ h2)
    linarith
  have hbern : 1 - 6 * δ ≤ (1 - δ) ^ 6 := by
    have h01 : 0 ≤ 1 - δ := by linarith [min_le_left (1 / 2 : ℝ) (ε / (12 * C))]
    have h1 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith
    have h2 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by nlinarith
    have h3 : 1 - 4 * δ ≤ (1 - δ) ^ 4 := by nlinarith
    have h4 : 1 - 5 * δ ≤ (1 - δ) ^ 5 := by nlinarith
    nlinarith
  have hfinal : C - ε ≤ C * (1 - δ) ^ 6 := by
    have := mul_le_mul_of_nonneg_left hbern hC_pos.le
    linarith
  exact hfinal.trans hdens

end TruthMines.Combinatorics.SixVertexInducibility
