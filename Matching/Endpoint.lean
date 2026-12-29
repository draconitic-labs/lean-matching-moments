module

public import Matching.Reflect

/-!
# One unrestricted boundary row or column
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Front

open Finset

variable {n : ℕ}

def PairTail (E : Fin (n+1) → Fin (n+1) → Prop) :=
  ∃ (c : Fin n → Bool) (B : Bool → Fin (n+1) → Prop),
    ∀ i j, E i.succ j ↔ B (c i) j

variable (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E]

theorem rank_of_pair_tail (hpm : ∃ σ, IsPerfectMatching E σ) (ht : PairTail E) :
    rank E ≤ (((n+1)*((n+1)-1)/2 : ℕ) : ℕ∞) := by
  apply rank_of_two_minors E hpm
  obtain ⟨c,B,h⟩ := ht
  intro j _
  exact ⟨c,fun b l ↦ B b (j.succAbove l),fun i l ↦ h _ _⟩

end BipartiteRank.Front

namespace BipartiteRank
open Front

variable {n : ℕ} (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E]

/-- The first or the last row may be arbitrary. All other rows
are divided into two classes of identical neighborhoods. -/
theorem rank_one_end_row (hpm : ∃ σ, IsPerfectMatching E σ)
    (ht : PairTail E ∨ PairTail (reflected E)) :
    rank E ≤ (((n+1)*((n+1)-1)/2 : ℕ) : ℕ∞) := by
  rcases ht with h|h
  · exact rank_of_pair_tail E hpm h
  obtain ⟨σ,p⟩ := hpm
  rw [rank_reflected E]
  exact rank_of_pair_tail (reflected E) ⟨_,(reflected_perm E σ).mp p⟩ h

/-- The analogous result for a first or last column. -/
theorem rank_one_end_column (hpm : ∃ σ, IsPerfectMatching E σ)
    (ht : PairTail (fun i j ↦ E j i) ∨ PairTail (reflected (fun i j ↦ E j i))) :
    rank E ≤ (((n+1)*((n+1)-1)/2 : ℕ) : ℕ∞) := by
  obtain ⟨σ,p⟩ := hpm
  rw [rank_swap E]
  exact rank_one_end_row _ ⟨σ⁻¹,fun i ↦ by simpa [Equiv.Perm.coe_inv] using p (σ⁻¹ i)⟩ ht

end BipartiteRank
