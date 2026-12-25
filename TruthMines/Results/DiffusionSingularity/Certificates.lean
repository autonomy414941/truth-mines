module

public import TruthMines.Results.DiffusionSingularity.Kinetics
public import Mathlib.Algebra.Module.Pi

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

/-! The profile depends on a parameter n. Coefficients may depend on n.
The same finite expression tree must work at all n. The degree bound in
`Can` is uniform, so we can later choose n beyond the degree of the tree.

Adapted from the homogeneous lift and support control step of the
Alpöge–Anonymous–Claude auxiliary polynomial argument. Here weights
are total multiplicities, coefficients belong to a positive cone and
attaching a common complex to both sides realizes multiplication.
The README gives the checked source modules and the correspondence. -/

variable {J Ω : Type} (q : Ω → ℕ) (X : J → Ω → ℝ)

inductive Cert : (Ω → ℝ) → Prop
  | coeff (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) : Cert (fun x => f (q x))
  | coord (j : J) : Cert (X j)
  | add {a b} : Cert a → Cert b → Cert (a+b)
  | mul {a b} : Cert a → Cert b → Cert (a*b)

def certificates : Cone Ω where
  mem := Cert q X
  const {a} h := .coeff (fun _ => a) (fun _ => h)
  add := .add
  mul := .mul

variable [DecidableEq J] (e : J → ℝ)

/-- Synthesis at every sufficiently large homogeneous reaction order. -/
def Can (F : J → Ω → ℝ) : Prop :=
  ∃ k : ℕ, ∀ n N : ℕ, k ≤ N → ∃ L : List (Exchange J),
    (∀ r ∈ L, r.balanced e ∧ r.src.length = N ∧ r.dst.length = N) ∧
    ∀ x : Ω, q x = n → ∀ i, field L (fun j => X j x) i = F i x

namespace Can

variable {q X e} {F G : J → Ω → ℝ}

lemma zero : Can q X e 0 :=
  ⟨0,fun _ _ _ => ⟨[],by simp, by simp [field]⟩⟩

lemma eq (h : Can q X e F) (he : F = G) : Can q X e G := he ▸ h

lemma add (h : Can q X e F) (k : Can q X e G) : Can q X e (F+G) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨max a b,?_⟩
  intro n N hN
  obtain ⟨L,hL,h₁⟩ := ha n N (le_trans (le_max_left _ _) hN)
  obtain ⟨M,hM,h₂⟩ := hb n N (le_trans (le_max_right _ _) hN)
  refine ⟨L++M,fun r h => (List.mem_append.mp h).elim (hL r) (hM r),?_⟩
  intro x hx i
  rw [field_append, h₁ x hx, h₂ x hx]
  rfl

lemma attachList (h : Can q X e F) (v : List J) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) :
    Can q X e ((fun x => c (q x) * mono (fun j => X j x) v) • F) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+v.length, ?_⟩
  intro n N hN
  rcases (hc n).eq_or_lt with hz|hp
  · exact ⟨[], by simp, fun x hx i => by simp [field,hx,← hz]⟩
  obtain ⟨L,hL,h'⟩ := hk n (N-v.length) (by omega)
  refine ⟨L.map (fun r => r.attach v (c n)),?_,?_⟩
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    obtain ⟨he,h₁,h₂⟩ := hL a ha
    refine ⟨Exchange.attach_balanced he v hp, ?_, ?_⟩ <;>
      simp only [Exchange.attach, List.length_append,h₁,h₂] <;> omega
  · intro x hx i
    rw [field_attach, h' x hx]
    simp [hx]

lemma smul {a : Ω → ℝ} (h : Can q X e F) (ha : certificates q X a) :
    Can q X e (a • F) := by
  change Cert q X a at ha
  induction ha generalizing F with
  | coeff f hf => simpa [mono] using h.attachList [] f hf
  | coord j => simpa [mono] using h.attachList [j] (fun _ => 1) (fun _ => zero_le_one)
  | add _ _ h₁ h₂ => rw [add_smul]; exact (h₁ h).add (h₂ h)
  | mul _ _ h₁ h₂ => rw [mul_smul]; exact h₁ (h₂ h)

lemma basic {a : J} (ha : X a = 1) (r : Exchange J) (hr : r.balanced e)
    (hl : r.src.length = r.dst.length)
    (hF : ∀ x i, r.force (fun j => X j x) i = F i x) : Can q X e F := by
  refine ⟨r.src.length, ?_⟩
  intro n N hN
  let v := List.replicate (N-r.src.length) a
  refine ⟨[r.attach v 1],?_,?_⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    refine ⟨Exchange.attach_balanced hr v zero_lt_one, ?_,?_⟩ <;>
      simp only [Exchange.attach, List.length_append,v,List.length_replicate] <;> omega
  · intro x _ i
    simp [field, Exchange.attach_force, v, mono_replicate, ha, hF]

end Can

end TruthMines.Results.DiffusionSingularity
