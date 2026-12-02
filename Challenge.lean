module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.SetTheory.Cardinal.Finite


@[expose] public section

namespace Arxiv180609209

/-- Finite digraphs (loops allowed) on a nonempty vertex set `Fin (n + 1)`. -/
def FinDigraph : Type := Σ n : ℕ, Digraph (Fin (n + 1))

/-- Isomorphism of finite digraphs. -/
def IsIsoRel (G H : FinDigraph) : Prop :=
  ∃ e : Fin (G.1 + 1) ≃ Fin (H.1 + 1), ∀ a b, G.2.Adj a b ↔ H.2.Adj (e a) (e b)

/-- `G` is isomorphic to an induced substructure of `H`. -/
def IsSubstructure (G H : FinDigraph) : Prop :=
  ∃ f : Fin (G.1 + 1) → Fin (H.1 + 1), Function.Injective f ∧
    ∀ a b, G.2.Adj a b ↔ H.2.Adj (f a) (f b)

/-- `D`: isomorphism types of finite nonempty digraphs. -/
def D : Type := Quot IsIsoRel

/-- The induced-substructure ordering `⊑` on `D`. -/
def SubLE (x y : D) : Prop :=
  ∃ G H : FinDigraph, Quot.mk _ G = x ∧ Quot.mk _ H = y ∧ IsSubstructure G H

/-- The number of vertices `|V(G)| ≥ 1` of an isomorphism type `x : D`. -/
def vertexCount : D → ℕ :=
  Quot.lift (fun G : FinDigraph => G.1 + 1) fun G H ⟨e, _⟩ =>
    (Fintype.card_fin (G.1 + 1)).symm.trans
      ((Fintype.card_congr e).trans (Fintype.card_fin (H.1 + 1)))

/-- The normal factor `Z_2^4 × S_4` of Kunos's group. -/
abbrev N : Type := (Fin 4 → Multiplicative (ZMod 2)) × Equiv.Perm (Fin 4)

/-- The coordinate involution swapping `0 ↔ 1` (`p ↔ q`) and `2 ↔ 3` (`r ↔ s`). -/
def coordSwap : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- The involutive automorphism `α(1) : (p, q, r, s, π) ↦ (q, p, s, r, (BC) π (BC))` of `N`. -/
def alphaOne : N ≃* N where
  toFun x := (fun i => x.1 (coordSwap i), Equiv.swap 1 2 * x.2 * Equiv.swap 1 2)
  invFun x := (fun i => x.1 (coordSwap i), Equiv.swap 1 2 * x.2 * Equiv.swap 1 2)
  left_inv x := Prod.ext
    (funext fun ⟨i, hi⟩ => congr_arg x.1
      (match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl))
    (Equiv.ext fun k => by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self])
  right_inv x := Prod.ext
    (funext fun ⟨i, hi⟩ => congr_arg x.1
      (match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl))
    (Equiv.ext fun k => by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self])
  map_mul' x y := Prod.ext rfl
    (Equiv.ext fun k => by simp only [Prod.snd_mul, Equiv.Perm.mul_apply, Equiv.swap_apply_self])

/-- The semidirect-product action `α : Z_2 →* Aut(Z_2^4 × S_4)` with `α(0) = 1` and
`α(1) = alphaOne`. -/
def alpha : Multiplicative (ZMod 2) →* MulAut N where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else alphaOne
  map_one' := if_pos rfl
  map_mul' g h :=
    (show ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : MulAut N) else alphaOne) =
          (if a = 0 then 1 else alphaOne) * (if b = 0 then 1 else alphaOne) from
      fun ⟨a, ha⟩ ⟨b, hb⟩ =>
        match a, ha, b, hb with
        | 0, _, 0, _ => (one_mul (1 : MulAut N)).symm
        | 0, _, 1, _ => (one_mul (alphaOne : MulAut N)).symm
        | 1, _, 0, _ => (mul_one (alphaOne : MulAut N)).symm
        | 1, _, 1, _ => MulEquiv.ext fun x => (alphaOne.left_inv x).symm)
      (Multiplicative.toAdd g) (Multiplicative.toAdd h)

/-- Sharp three-level rigidity of `(D, SubLE)`. -/
theorem aut_eq_id_of_fixes_le_three (φ : SubLE ≃r SubLE)
    (h : ∀ x : D, vertexCount x ≤ 3 → φ x = x) : φ = RelIso.refl SubLE := by
  sorry

/-- Affirmative resolution of Conjecture 4 of Kunos (Order 38, 2021; `arXiv:1806.09209`). -/
theorem arxiv_1806_09209 :
    Nonempty ((SubLE ≃r SubLE) ≃* (N ⋊[alpha] Multiplicative (ZMod 2))) := by
  sorry

/-- The automorphism group of `(D, SubLE)` has exact cardinality `768`. -/
theorem card_aut_subLE : Nat.card (SubLE ≃r SubLE) = 768 := by
  sorry

end Arxiv180609209

end
