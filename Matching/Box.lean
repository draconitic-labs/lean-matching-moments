module
public import Matching.Pick
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Linarith

/-!
# When two sequences of iterates first meet

A deficient rectangle with minimal side sum gives a pair of powers
that span each other modulo the earlier powers. The same relation
persists at every subsequent step, by applying the linear map.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Layers.Plan
open Finset Module Submodule

variable {N : ℕ}
abbrev Vec (N : ℕ) := Fin N → ℚ
abbrev Space (N : ℕ) := Submodule ℚ (Vec N)
abbrev Sequence (N : ℕ) := Bool → ℕ → Vec N
variable (v : Sequence N) (p r : Bool → ℕ)

def width (r : Bool → ℕ) := r true + r false
def advance (r : Bool → ℕ) (h : ℕ) (b : Bool) := r b + h
def step (r : Bool → ℕ) (b i : Bool) : ℕ := if i = b then r i + 1 else r i

def box (v : Sequence N) (r : Bool → ℕ) : Space N :=
  span ℚ (Set.range fun j : (b : Bool) × Fin (r b) ↦ v j.1 j.2.val)

theorem in_box (b : Bool) {k : ℕ} (hk : k < r b) : v b k ∈ box v r :=
  subset_span ⟨⟨b,k,hk⟩,rfl⟩

theorem box_le {S : Space N} (h : ∀ b k, k < r b → v b k ∈ S) :
    box v r ≤ S := by
  rw [box,span_le]
  rintro _ ⟨⟨b,k⟩,rfl⟩
  exact h b _ k.isLt

theorem box_mono {r t : Bool → ℕ} (h : ∀ b, r b ≤ t b) : box v r ≤ box v t :=
  box_le _ _ fun b _ hk ↦ in_box _ _ _ (hk.trans_le (h b))

theorem box_dim : finrank ℚ (box v r) ≤ width r := by
  let f := fun j : (b : Bool) × Fin (r b) ↦ v j.1 j.2.val
  have h := finrank_span_finset_le_card (R := ℚ) (univ.image f)
  rw [coe_image,coe_univ,Set.image_univ] at h
  apply h.trans (card_image_le.trans _)
  simp [Fintype.card_sigma,width]

theorem single_step (b : Bool) :
    box v (step r b) = box v r ⊔ span ℚ {v b (r b)} := by
  apply le_antisymm
  · apply box_le
    intro i k hk
    by_cases e : i = b
    · subst i
      simp [step] at hk
      rcases hk.lt_or_eq with h|h
      · exact (show box v r ≤ box v r ⊔ span ℚ {v b (r b)} from le_sup_left) (in_box v r b h)
      rw [h]
      exact (show span ℚ {v b (r b)} ≤ box v r ⊔ span ℚ {v b (r b)} from le_sup_right)
        (subset_span (Set.mem_singleton _))
    apply (show box v r ≤ box v r ⊔ span ℚ {v b (r b)} from le_sup_left)
    exact in_box v r i (by simpa [step,e] using hk)
  · refine sup_le (box_mono _ (fun i ↦ by unfold step; split <;> omega)) ?_
    rw [span_le]
    exact Set.singleton_subset_iff.mpr (in_box v _ b (by simp [step]))

theorem step_dim (b : Bool) :
    finrank ℚ (box v (step r b)) ≤ finrank ℚ (box v r) + 1 := by
  rw [single_step]
  apply le_trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Nat.add_le_add_left
  have h := finrank_span_finset_le_card (R := ℚ) ({v b (r b)} : Finset (Vec N))
  rw [coe_singleton,card_singleton] at h
  exact h

structure Covers (v : Sequence N) (p : Bool → ℕ) : Prop where
  one : ∀ (S : Space N) b, (∀ k, v b k ∈ S) → p b ≤ finrank ℚ S
  all : ∀ (S : Space N), (∀ b k, v b k ∈ S) → S = ⊤

variable (T : Vec N →ₗ[ℚ] Vec N)

theorem map_box (h : ∀ b k, T (v b k) = v b (k+1)) :
    (box v r).map T ≤ box v (advance r 1) := by
  rw [map_le_iff_le_comap]
  apply box_le
  intro b k hk
  rw [mem_comap,h]
  exact in_box v _ b (by unfold advance; omega)

theorem stable (h : ∀ b k, T (v b k) = v b (k+1))
    (S : Space N) (hs : (S.map T) ≤ S) (b : Bool) (hb : v b 0 ∈ S) :
    ∀ k, v b k ∈ S := by
  intro k
  induction k with
  | zero => exact hb
  | succ k ih =>
    rw [← h]
    exact hs (mem_map_of_mem ih)

end BipartiteRank.Layers.Plan
