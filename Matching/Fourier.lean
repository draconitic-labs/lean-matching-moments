module

public import Matching.Energy
public import Matching.NormProduct
public import Matching.Vanish
public import Matching.Mask
import Mathlib.Tactic

/-!
# A rank bound from the Fourier matrix

If a graph of prime order n on each side misses at most r entries
in each row and c in each column, and r*c < n, the matching rank is
at most choose(n,2).
-/

@[expose] public section
noncomputable section
open Polynomial Finset Matrix
namespace BipartiteRank.Fourier

variable {n r c p d : ℕ}
variable (E : Fin n → Fin n → Prop) [DecidableRel E]

theorem determinant (z : ℂ) :
    (generating E).eval₂ (Int.castRingHom ℂ) z = (masked E z).det := by
  let ev := eval₂RingHom (Int.castRingHom ℂ) z
  change ev _ = _
  rw [Matrix.det_apply', generating, map_sum, matchings, sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases he : IsPerfectMatching E π
  · rw [ite_eq_left he, map_zsmul, map_pow]
    have e : ev X = z := by simp [ev]
    simp only [e,zsmul_eq_mul,masked,of_apply,ite_eq_left (he _),frame,weight,
      Finset.prod_pow_eq_pow_sum]
  · rw [ite_eq_right he]
    unfold IsPerfectMatching at he
    push Not at he
    obtain ⟨i,hi⟩ := he
    rw [prod_eq_zero (i:=i) (mem_univ _) (by simp [masked,hi]),mul_zero]

def entries := ∑ i, (univ.filter fun j => E i j).card

theorem squared (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ i, ∑ j, ‖masked E z j i‖^2 = (entries E : ℝ) := by
  unfold entries
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_boole]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : E i j <;> simp [masked,e,frame,hz]

/-- The modulus need not equal the size. -/
theorem rank_of_test (hn : 0 < n) (hp : p.Prime)
    (hne : ∀ z : ℂ, IsPrimitiveRoot z p → (masked E z).det ≠ 0)
    (t : ℝ) (ht : (entries E : ℝ) ≤ n*t)
    (hcap : t^(n*(p-1)) < ((p:ℝ)^(d+1))^2) : rank E ≤ (d : ℕ∞) := by
  by_contra h
  have hz : ∀ m ≤ d, g E m = 0 :=
    fun _ hm => by_contra fun g' => h (rank_le_of_ne E hm g')
  apply detect hp _ (t^n) _ _ (by rwa [←pow_mul]) (vanish E hz)
  · intro z h
    rw [determinant]
    exact hne z h
  · intro z h
    rw [determinant]
    apply det_bound hn
    rw [squared _ _ (h.norm'_eq_one hp.ne_zero)]
    exact ht

theorem rank_dense (hn : n.Prime)
    (hr : ∀ i, (univ.filter fun j => ¬E i j).card ≤ r)
    (hc : ∀ j, (univ.filter fun i => ¬E i j).card ≤ c)
    (h : r*c < n) : rank E ≤ ((n.choose 2 : ℕ) : ℕ∞) := by
  refine rank_of_test E hn.pos hn (fun _ hz => nonsingular E hz hr hc h)
    (n:ℝ) ?_ ?_
  · have H : entries E ≤ n*n := by
      unfold entries
      refine (Finset.sum_le_sum (g:=fun _ => n) ?_).trans ?_
      · intro i _
        simpa using Finset.card_filter_le (s:=univ) (p:=fun j => E i j)
      · simp
    exact_mod_cast H
  · rw [← pow_mul]
    apply pow_lt_pow_right₀ (by exact_mod_cast hn.one_lt)
    rw [Nat.choose_two_right]
    omega

end BipartiteRank.Fourier
