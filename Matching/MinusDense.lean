module

public import Matching.MinusSum
public import Matching.MinusAverage

/-!
# Dense masks one below a prime
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Fourier

/-- At most h holes per row and column suffice when 4 h² < n and n+1
is prime. The proof also forces the existence of a perfect matching. -/
theorem rank_dense_one_less {n h : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hp : (n+1).Prime)
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ h)
    (hc : ∀ j, (univ.filter fun i => ¬E i j).card ≤ h)
    (hsize : 4*h^2 < n) :
    rank E ≤ ((n.choose 2 : ℕ) : ℕ∞) := by
  obtain ⟨z,hz,hne⟩ := exists_cut E hp hr hc hsize
  exact rank_one_less E hp hz hne

end BipartiteRank.Fourier
