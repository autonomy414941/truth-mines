module

public import TruthMines.Results.SymplecticTorus.Statement
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

/-- A witness for positive third orbifold cohomology. The first alternative is an invariant
alternating trilinear form, written in curried form. The second uses the metric to
identify a one-form on a fixed component with a tangent vector fixed by the stabilizer
of that component inside the centralizer. -/
def hasThird (A : Action G V Λ) : Prop :=
  (∃ w : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ, w ≠ 0 ∧
    (∀ x y z, w x y z = - w y x z) ∧ (∀ x y z, w x y z = w y z x) ∧
    ∀ g x y z, w (A.ρ g x) (A.ρ g y) (A.ρ g z) = w x y z) ∨
  ∃ (g : G) (x v : V), A.sector g x ∧ v ≠ 0 ∧ A.ρ g v = v ∧
     ∀ h, Commute h g → A.same g (A.act h x) x → A.ρ h v = v

/-- An affine reflection of the torus with nonempty fixed set. -/
def Mirror (A : Action G V Λ) (g : G) : Prop := ∃ x, A.sector g x

/-- There is at most one component of the fixed set. -/
def ConnectedFixed (A : Action G V Λ) (g : G) : Prop :=
  ∀ x y, A.sector g x → A.sector g y → A.same g x y

lemma Mirror.dim (hg : A.Mirror g) : finrank ℝ (A.normal g) = 4 :=
  hg.choose_spec.1

lemma Mirror.ne_bot (hg : A.Mirror g) : A.normal g ≠ ⊥ := by
  intro e
  have hd := hg.dim
  rw [e, finrank_bot] at hd
  exact (by decide : (0:ℕ) ≠ 4) hd

lemma Mirror.exists_ne (hg : A.Mirror g) : ∃ x ∈ A.normal g, x ≠ (0 : V) :=
  Submodule.exists_mem_ne_zero_of_ne_bot hg.ne_bot

@[simp] lemma rho_one (A : Action G V Λ) (x : V) : A.ρ 1 x = x := by rw [map_one]; rfl

lemma rho_mul (A : Action G V Λ) (g h : G) (x : V) :
    A.ρ (g * h) x = A.ρ g (A.ρ h x) := by rw [map_mul]; rfl

@[simp] lemma rho_inv_apply (A : Action G V Λ) (g : G) (x : V) :
    A.ρ g⁻¹ (A.ρ g x) = x := by rw [← rho_mul, inv_mul_cancel, rho_one]

@[simp] lemma rho_apply_inv (A : Action G V Λ) (g : G) (x : V) :
    A.ρ g (A.ρ g⁻¹ x) = x := by rw [← rho_mul, mul_inv_cancel, rho_one]

lemma move_apply (A : Action G V Λ) (g : G) (x : V) :
    A.move g x = x - A.ρ g x := rfl

lemma move_mem (A : Action G V Λ) (g : G) (x : V) : A.move g x ∈ A.normal g :=
  ⟨x, rfl⟩

lemma move_integral (A : Action G V Λ) (g : G) (hx : x ∈ Λ) : A.move g x ∈ Λ :=
  Λ.sub_mem hx (A.integral g x hx)

lemma inner_rho (A : Action G V Λ) (g : G) (x y : V) :
    ⟪A.ρ g x, y⟫ = ⟪x, A.ρ g⁻¹ y⟫ := by
  simpa using A.iso g x (A.ρ g⁻¹ y)

lemma inner_move (A : Action G V Λ) (g : G) (x y : V) :
    ⟪A.move g x, y⟫ = ⟪x, A.move g⁻¹ y⟫ := by
  rw [move_apply, move_apply, inner_sub_left, inner_sub_right, inner_rho]

lemma mem_perp_iff : x ∈ (A.normal g)ᗮ ↔ A.ρ g x = x := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx
    have hv := hx (A.move g x) (A.move_mem g x)
    rw [move_apply, inner_sub_left] at hv
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, inner_sub_right, inner_sub_right, A.iso, real_inner_comm (A.ρ g x) x]
    linarith
  · rintro hx _ ⟨v, rfl⟩
    rw [move_apply, inner_sub_left, ← hx, A.iso, hx, sub_self]

lemma mem_perp_move : x ∈ (A.normal g)ᗮ ↔ A.move g x = 0 := by
  rw [mem_perp_iff, move_apply, sub_eq_zero, eq_comm]

lemma normal_inv [FiniteDimensional ℝ V] (A : Action G V Λ) (g : G) : A.normal g⁻¹ = A.normal g := by
  calc
    _ = (A.normal g⁻¹)ᗮᗮ := (Submodule.orthogonal_orthogonal _).symm
    _ = (A.normal g)ᗮᗮ := by
      congr 1
      ext v
      rw [mem_perp_iff, mem_perp_iff]
      constructor
      · intro e
        exact (congrArg (A.ρ g) e).symm.trans (rho_apply_inv A g v)
      · intro e
        exact (congrArg (A.ρ g⁻¹) e).symm.trans (rho_inv_apply A g v)
    _ = _ := Submodule.orthogonal_orthogonal _

lemma rho_self_mem (hx : x ∈ A.normal g) : A.ρ g x ∈ A.normal g := by
  rw [← sub_sub_cancel x (A.ρ g x)]
  exact (A.normal g).sub_mem hx (A.move_mem g x)

lemma rho_inv_mem [FiniteDimensional ℝ V] (hx : x ∈ A.normal g) : A.ρ g⁻¹ x ∈ A.normal g := by
  rw [← normal_inv A g] at hx ⊢
  exact rho_self_mem hx

lemma normal_I (hx : x ∈ A.normal g) : A.I x ∈ A.normal g := by
  obtain ⟨v, rfl⟩ := hx
  simpa only [move_apply, map_sub, A.commI] using (A.move_mem g (A.I v))

lemma normal_J (hx : x ∈ A.normal g) : A.J x ∈ A.normal g := by
  obtain ⟨v, rfl⟩ := hx
  simpa only [move_apply, map_sub, A.commJ] using (A.move_mem g (A.J v))

lemma move_conj (A : Action G V Λ) (a g : G) (x : V) :
    A.move (a * g * a⁻¹) (A.ρ a x) = A.ρ a (A.move g x) := by
  simp only [move_apply, rho_mul, rho_inv_apply, map_sub]

lemma normal_conj (A : Action G V Λ) (a g : G) :
    A.normal (a * g * a⁻¹) = (A.normal g).map (A.ρ a).toLinearMap := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨A.move g (A.ρ a⁻¹ v), A.move_mem _ _, ?_⟩
    change A.ρ a _ = _
    rw [← move_conj, rho_apply_inv]
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨A.ρ a v, A.move_conj a g v⟩

lemma act_mul_sub (A : Action G V Λ) (g h : G) (x : V) :
    A.act g (A.act h x) - A.act (g*h) x ∈ Λ := by
  simpa only [act, map_add, rho_mul, add_assoc, add_sub_add_left_eq_sub] using
    (show A.ρ g (A.ρ h x) + (A.ρ g (A.b h) + A.b g) -
      (A.ρ g (A.ρ h x) + A.b (g*h)) ∈ Λ by
      rw [add_sub_add_left_eq_sub]
      exact A.cocycle g h)

lemma act_sub (A : Action G V Λ) (g : G) (x y : V) :
    A.act g x - A.act g y = A.ρ g (x-y) := by
  rw [act, act, add_sub_add_right_eq_sub, map_sub]

lemma sector_conj (hg : A.sector g x) (a : G) :
    A.sector (a * g * a⁻¹) (A.act a x) := by
  refine ⟨by rw [normal_conj, LinearEquiv.finrank_map_eq, hg.1], ?_⟩
  have h₁ := A.act_mul_sub (a*g*a⁻¹) a x
  rw [inv_mul_cancel_right] at h₁
  have h₂ := A.act_mul_sub a g x
  have h₃ := A.integral a _ hg.2
  rw [← act_sub] at h₃
  convert Λ.add_mem (Λ.sub_mem h₁ h₂) h₃ using 1
  abel

lemma Mirror.conj (hg : A.Mirror g) (a : G) : A.Mirror (a*g*a⁻¹) :=
  ⟨_, sector_conj hg.choose_spec a⟩

lemma fixed_mul (h₁ : A.act g x - x ∈ Λ) (h₂ : A.act h x - x ∈ Λ) :
    A.act (g*h) x - x ∈ Λ := by
  have h₃ := A.integral g _ h₂
  rw [← act_sub] at h₃
  convert Λ.sub_mem (Λ.add_mem h₃ h₁) (A.act_mul_sub g h x) using 1
  abel

lemma fixed_inv (h₁ : A.act g x - x ∈ Λ) : A.act g⁻¹ x - x ∈ Λ := by
  have hb : A.act 1 x - x ∈ Λ := by
    simpa [act] using A.cocycle 1 1
  have h₂ := A.integral g⁻¹ _ h₁
  rw [← act_sub] at h₂
  have h₃ := A.act_mul_sub g⁻¹ g x
  rw [inv_mul_cancel] at h₃
  convert Λ.sub_mem (Λ.add_mem h₃ hb) h₂ using 1
  abel

lemma sector_inv [FiniteDimensional ℝ V] (hg : A.sector g x) : A.sector g⁻¹ x :=
  ⟨by rw [normal_inv]; exact hg.1, fixed_inv hg.2⟩

lemma connected_of_surj (hs : ∀ u ∈ A.normal g, u ∈ Λ → ∃ v ∈ Λ, A.move g v = u) :
    A.ConnectedFixed g := by
  intro a b ha hb
  have hi : A.move g (a-b) ∈ Λ := by
    rw [move_apply, ← act_sub]
    convert Λ.sub_mem hb.2 ha.2 using 1
    abel
  obtain ⟨v, hv, e⟩ := hs _ (A.move_mem _ _) hi
  exact ⟨v, hv, by rw [map_sub, e, sub_self]⟩

lemma connected_of_pair (hs : ∀ u ∈ A.normal g, A.move g (A.move h u) = u) :
    A.ConnectedFixed g :=
  connected_of_surj fun u hu hl => ⟨_, A.move_integral h hl, hs u hu⟩

lemma same_of_perp (hh : A.Mirror h) (hp : A.normal h ≤ (A.normal g)ᗮ) (v : V) :
    A.same g (A.act h v) v := by
  obtain ⟨p, _, hfixed⟩ := hh
  refine ⟨_, hfixed, ?_⟩
  apply mem_perp_move.mp
  apply hp
  rw [show A.act h v - v - (A.act h p - p) = A.move h (p-v) by
    rw [move_apply, map_sub, act, act]; abel]
  exact A.move_mem _ _

lemma commute_of_perp (hp : A.normal h ≤ (A.normal g)ᗮ) : Commute h g := by
  apply A.faithful
  ext v
  have hg := mem_perp_iff.mp (hp (A.move_mem h v))
  have hh : A.normal g ≤ (A.normal h)ᗮ := by
    intro x hx
    exact (Submodule.mem_orthogonal' _ _).mpr fun y hy =>
      (Submodule.mem_orthogonal _ _).mp (hp hy) x hx
  have hv := mem_perp_iff.mp (hh (A.move_mem g v))
  rw [move_apply, map_sub] at hg hv
  rw [rho_mul, rho_mul]
  calc
    A.ρ h (A.ρ g v) = A.ρ h v - (A.ρ h v - A.ρ h (A.ρ g v)) := by abel
    _ = A.ρ g v - (v - A.ρ h v) := by rw [hv]; abel
    _ = _ := by rw [← hg]; abel

lemma Mirror.orbit (hg : A.Mirror g) :
    (⨆ a : G, A.normal (a * g * a⁻¹)) = ⊤ := by
  let N (a : G) := A.normal (a * g * a⁻¹)
  let S := ⨆ a, N a
  have le (a : G) : N a ≤ S := le_iSup N a
  have stable (f : V →ₗ[ℝ] V) (hf : ∀ a, ∀ x ∈ N a, f x ∈ S) :
      ∀ x ∈ S, f x ∈ S := by
    intro x hx
    exact Submodule.iSup_induction N (motive := fun x => f x ∈ S) hx hf
      (by rw [map_zero]; exact S.zero_mem)
      (fun x y hx hy => by rw [map_add]; exact S.add_mem hx hy)
  apply Or.resolve_left (A.irreducible S
    (stable A.I.toLinearEquiv.toLinearMap fun a _ hx => le a (normal_I hx))
    (stable A.J.toLinearEquiv.toLinearMap fun a _ hx => le a (normal_J hx))
    (fun h => stable (A.ρ h).toLinearMap ?_))
  · intro he
    exact (hg.conj 1).ne_bot (le_bot_iff.mp ((le 1).trans he.le))
  · intro a x hx
    apply le (h * a)
    dsimp only [N]
    rw [show h * a * g * (h * a)⁻¹ = h * (a * g * a⁻¹) * h⁻¹ by group, normal_conj]
    exact ⟨x, hx, rfl⟩

lemma Mirror.on_orbit (hg : A.Mirror g) {P : V → Prop}
    (hp : ∀ a, ∀ x ∈ A.normal (a * g * a⁻¹), P x)
    (h0 : P 0) (hs : ∀ x y, P x → P y → P (x+y)) (x : V) : P x := by
  have hx : x ∈ ⨆ a : G, A.normal (a * g * a⁻¹) := by rw [hg.orbit]; exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := P) hx hp h0 hs

lemma act_normal_pair (hx : A.sector g x) (hh : Commute h g) :
    A.sector g (A.act h x) := by
  have hcon := sector_conj hx h
  rw [hh.eq, mul_inv_cancel_right] at hcon
  exact hcon

lemma same_of_connected (hx : A.sector g x) (hh : Commute h g) (hc : A.ConnectedFixed g) :
    A.same g (A.act h x) x :=
  hc _ _ (act_normal_pair hx hh) hx

end TruthMines.Results.SymplecticTorus.Action
