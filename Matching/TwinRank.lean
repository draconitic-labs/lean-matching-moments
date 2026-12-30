module

public import Matching.TwinLoss
import Mathlib.Tactic

/-!
# The matching bound with repetition on just one side
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Twin

open Matrix Fourier Polynomial
open scoped Matrix
variable {p : ℕ}

open Period
variable (E : Fin (p+p) → Fin (p+p) → Prop) [DecidableRel E]

theorem upper_reduced (hp : p.Prime) :
    mass p (fun z => (Twin.reduced E (X:ℤ[X])).det.eval₂ (Int.castRingHom ℂ) z) ≤
      (p:ℝ)^(2*p*(p-1)*2) := by
  let u := (p:ℝ)^(p*2+(p+p))
  have hc := (Complex.card_primitiveRoots p).trans (Nat.totient_prime hp)
  unfold mass
  calc
    _ ≤ ∏ _ ∈ primitiveRoots p ℂ, u := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro z hz
      have h := (mem_primitiveRoots hp.pos).mp hz
      dsimp only [u]
      rw [reduced_value E h.pow_eq_one,norm_mul,norm_pow,Complex.norm_natCast,mul_pow,
        ←pow_mul,pow_add]
      exact mul_le_mul_of_nonneg_left (upper E hp h) (by positivity)
    _ = _ := by
      rw [prod_const,hc]
      unfold u
      rw [←pow_mul]
      congr 1
      ring

/-- A single nonzero value suffices. The first part of the graph can
have unrelated neighborhoods at i and i+p. -/
theorem rank_of_test (hp : p.Prime) (ht : twins E) {z : ℂ} (hz : IsPrimitiveRoot z p)
    (hne : (test E z).det ≠ 0) :
    rank E ≤ (((p+p).choose 2 : ℕ) : ℕ∞) := by
  by_contra e
  have h : ∀ r ≤ (p+p).choose 2, g E r = 0 :=
    fun _ hr => by_contra fun g' => e (rank_le_of_ne E hr g')
  have hq : (Twin.reduced E (X:ℤ[X])).det.eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
    rw [reduced_value E hz.pow_eq_one]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)) hne
  have lower := mass_floor hp _ (remove E hp.pos ht h) hz hq
  exact (pow_lt_pow_right₀ (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
    (show 2*p*(p-1)*2 < (2*p*(p-1)+1)*2 by omega)).not_ge
      (lower.trans (upper_reduced E hp))

/-- In the p by p intersection of the two masks, at most r holes per
row and c per column suffice if 2*r*c < p. -/
theorem rank_of_twins {r c : ℕ} (hp : p.Prime) (ht : twins E)
    (hr : ∀ i, (univ.filter fun j => ¬common E i j).card ≤ r)
    (hc : ∀ j, (gaps E j).card ≤ c)
    (h : 2*r*c < p) : rank E ≤ (((p+p).choose 2 : ℕ) : ℕ∞) := by
  have hz := Complex.isPrimitiveRoot_exp p hp.ne_zero
  exact Twin.rank_of_test E hp ht hz (Twin.nonsingular E hp hz hr hc h)

end BipartiteRank.Twin
