module

public import Matching.Marker
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# A bound from a single edge, regardless of the total matching count
-/

@[expose] public section
noncomputable section
open Finset

namespace BipartiteRank.Digits

variable {N k a p : ℕ}
variable (E : Fin N → Fin N → Prop) [DecidableRel E]

theorem digit_window (ha : 0 < a) (hk : 0 < k) (hn : 4*a*k < N) :
    ∃ p : ℕ, p.Prime ∧ k*(N-1) < p ∧ a*p+k ≤ N.choose 2 := by
  have h4 : 4*k ≤ 4*a*k := Nat.mul_le_mul_right _ (by omega)
  have h : 0 < k*(N-1) := Nat.mul_pos hk (by omega)
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ h.ne'
  refine ⟨p,hp,hlo,?_⟩
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have le : (4*a*k+1)*(N-1) ≤ N*(N-1) := Nat.mul_le_mul_right _ hn
  calc
    (a*p+k)*2 ≤ (a*(2*(k*(N-1)))+k)*2 := by gcongr
    _ = 4*a*k*(N-1)+2*k := by ring
    _ ≤ (4*a*k+1)*(N-1) := by rw [add_mul, one_mul]; omega
    _ ≤ N*(N-1) := le

theorem digit_sizes (hn : 5 ≤ N) (hk : 0 < k) (hb : k*(N-1) < p) :
    2*k+1 < p := by
  have h : k * 4 ≤ k * (N-1) := Nat.mul_le_mul_left k (by omega)
  omega

/-- A prime just above k(N-1) can give a larger k than Bertrand's postulate. -/
theorem rank_rare_prime (i j : Fin N) (hn : 5 ≤ N) (hk : 0 < k)
    (hp : p.Prime) (hb : k*(N-1) < p) (hd : p+k ≤ N.choose 2)
    (hc : let A := (matchings E).filter fun π => π i = j
          0 < A.card ∧ A.card ≤ 2*k+1) :
    rank E ≤ ((N.choose 2 : ℕ) : ℕ∞) := by
  have hs := digit_sizes hn hk hb
  let _ : Fact p.Prime := ⟨hp⟩
  refine rank_mark (a := 1) (c := 1) E (cell i j) hp (by simp) hb (by omega) (by simpa using hd) ?_ ?_
  · intro π _
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
      by_cases he : π i = j <;> simp [mark, cell_coeff, h, he]
  · have eq : ((matchings E).filter fun π => mark 1 (cell i j) π ≠ 0) =
        ((matchings E).filter fun π => π i = j) := by
      ext π
      simp [mark, cell_coeff]
    dsimp only
    rw [eq]
    exact ⟨hc.1,hc.2,hc.2.trans_lt hs⟩

/-- Exponentially many matchings are allowed outside the chosen edge. -/
theorem rank_rare (i j : Fin N) (hk : 0 < k) (hn : 4*k < N)
    (hc : let A := (matchings E).filter fun π => π i = j
          0 < A.card ∧ A.card ≤ 2*k+1) :
    rank E ≤ ((N.choose 2 : ℕ) : ℕ∞) := by
  obtain ⟨p,hp,hb,hd⟩ := digit_window (N := N) (a := 1) (by decide) hk (by simpa using hn)
  exact rank_rare_prime E i j (by omega) hk hp hb (by simpa using hd) hc

end BipartiteRank.Digits
