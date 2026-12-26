module

public import TruthMines.Results.DiffusionSingularity.Directions
public import Mathlib.Algebra.BigOperators.Module

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Filter Topology

variable {J Ω : Type} [DecidableEq J] {q : Ω → ℕ} {X : J → Ω → ℝ} {e : J → ℝ}
  {a b : J} {ε : ℝ} {w w' : Ω → ℝ} {F G : J → Ω → ℝ}

/-- The extra anchor transfer needed for a prescribed motion. -/
def WithCost (q : Ω → ℕ) (X : J → Ω → ℝ) (e : J → ℝ) (a b : J)
    (w : Ω → ℝ) (F : J → Ω → ℝ) : Prop :=
  Can q X e (w • dir a b + F)

namespace WithCost

theorem add (h : WithCost q X e a b w F) (h' : WithCost q X e a b w' G) :
    WithCost q X e a b (w+w') (F+G) := by
  unfold WithCost at *
  apply (h.add h').eq
  rw [add_smul,add_add_add_comm]

theorem smul {u : Ω → ℝ} (h : WithCost q X e a b w F) (hu : certificates q X u) :
    WithCost q X e a b (u*w) (u • F) := by
  unfold WithCost at *
  exact (h.smul hu).eq (by rw [smul_add, mul_smul])

theorem raise (h : WithCost q X e a b w F) (hh : Hubs X e a b ε)
    (hp : certificates q X (w'-w)) : WithCost q X e a b w' F := by
  unfold WithCost at *
  apply ((hh.pay hp).add h).eq
  rw [← add_assoc, ← add_smul, sub_add_cancel]

theorem sum {ι : Type} (s : Finset ι) (D : ι → Ω → ℝ) (U : ι → J → Ω → ℝ)
    (h : ∀ i ∈ s, WithCost q X e a b (D i) (U i)) :
    WithCost q X e a b (∑ i ∈ s, D i) (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [WithCost, Finset.sum_empty, zero_smul, zero_add]; exact Can.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end WithCost

namespace Hubs

variable (h : Hubs X e a b ε)

include h in
lemma amplify_cost {u v : J} (hu : X u = 1) (he : e u = e v) {m : ℕ} {s : ℝ}
    {p r : Ω → ℝ} (hp : certificates q X p) (hr : certificates q X r)
    (heq : p*(1-C ε*X v^m) - r*(X v^m-C ε) = C s)
    (hb : certificates q X (C 6 - (p*(1-C ε*X v^m) + r*(X v^m-C ε)))) :
    WithCost q X e a b (C 6) ((C (s*m) : Ω → ℝ) • dir u v) := by
  have hx := (h.amplified u v he m).smul hp
  have hy := (h.amplified v u he.symm m).smul hr
  rw [hu,one_pow] at hx
  rw [hu,one_pow,mul_one] at hy
  apply WithCost.raise _ h hb
  apply (hx.add hy).eq
  have hs : (dir v u : J → Ω → ℝ) = -dir u v := by
    ext i x
    simp only [dir, Pi.neg_apply]
    ring
  rw [hs, c_mul, ← heq]
  ext i x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
  ring

/-- A signed motion within one group can have an arbitrarily small
anchor cost. The two high-order exchanges differ by the sign of that motion. -/
theorem cheap {u v : J} {z : Ω → ℝ} (hu : X u = 1)
    (hx : (certificates q X).Safe (X v)) (hz : (certificates q X).Bdd z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : J → ℝ, Hubs X e a b t → e u = e v →
      WithCost q X e a b (C δ) (z • dir u v) := by
  let P := certificates q X
  obtain ⟨y,w,hy,hw,hy',hw',he⟩ := hz.split
  obtain ⟨l,hl,hl'⟩ := (hy'.add hw').upper
  obtain ⟨m,hm⟩ := exists_nat_gt (6*l/δ)
  have hm' : 0 < (m : ℝ) := lt_trans (div_pos (by linarith) hδ) hm
  filter_upwards [(hx.pow m).weights] with t ht
  intro e h hsame
  obtain ⟨p,r,hp,hr,h₀,h₁⟩ := ht 1 (by norm_num) le_rfl
  obtain ⟨p',r',hp',hr',h₀',h₁'⟩ := ht (-1) le_rfl (by norm_num)
  have hpos := (h.amplify_cost hu hsame hp hr h₀ h₁).smul hy
  have hneg := (h.amplify_cost hu hsame hp' hr' h₀' h₁').smul hw
  have hc := (hpos.add hneg).smul (P.const (inv_pos.mpr hm').le)
  have heq : (C (m : ℝ)⁻¹ : Ω → ℝ) • (y • ((C (1*m) : Ω → ℝ) • dir (Ω := Ω) u v) +
      w • ((C (-1*m) : Ω → ℝ) • dir (Ω := Ω) u v)) = z • dir (Ω := Ω) u v := by
    rw [he]
    ext i x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, c_apply]
    field_simp
    ring
  rw [heq] at hc
  apply hc.raise h
  have hd : (m : ℝ)⁻¹ * 6 * l ≤ δ := by
    field_simp
    linarith [(div_lt_iff₀ hδ).mp hm]
  apply P.upper _ hd
  exact P.of_ring (P.scale (show 0 ≤ (m : ℝ)⁻¹ * 6 by positivity) hl') fun i => by simp; ring

end Hubs

end TruthMines.Results.DiffusionSingularity
