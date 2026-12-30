module

public import Matching.PeriodCorner
public import Matching.MinusDense
import Mathlib.Tactic

/-!
# Matching rank for arbitrarily many copies of a prime block
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

open Matrix Polynomial Fourier
variable {p k a : ℕ}

variable (B : ℕ → ℕ → Prop) [DecidableRel B]

def allowance (p a k : ℕ) :=
  cost p (p*a+k)*(p-1) + a * p.choose 2 + k.choose 2

theorem allocation (hp : 0 < p) (a : ℕ) (hk : k ≤ p) :
    (p*a+k).choose 2 = cost p (p*a+k) + allowance p a k := by
  rw [budget hp a hk]
  unfold allowance
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  have e := Nat.mul_le_mul_left (cost p (p*a+k)) hp
  rw [Nat.mul_one,Nat.mul_comm (cost _ _) p] at e
  rw [Nat.mul_comm (cost _ _) p]
  omega

theorem mass_ceiling (hp : p.Prime) (a : ℕ) (hk : k ≤ p) (h : capped B p k) :
    mass p (fun z => (reduced B p (p*a+k)).eval₂ (Int.castRingHom ℂ) z) ≤
      (p:ℝ)^(allowance p a k * 2) := by
  rw [mass_reduced B hp a hk]
  have h₁ := pow_le_pow_left₀ (mass_nonneg _ _) (cap_main B hp) a
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (show (0:ℝ) ≤ (p:ℝ)^(cost p (p*a+k)*(p-1)*2) by positivity)
  refine (mul_le_mul h₂ h (mass_nonneg _ _) (by positivity)).trans_eq ?_
  rw [←pow_mul,←pow_add,←pow_add]
  congr 1
  unfold allowance
  ring

/-- Both determinant tests use the same primitive p-th root. -/
theorem rank_of_corner (hp : p.Prime) (a : ℕ) (hk : k ≤ p) (h : capped B p k)
    {v : ℂ} (hv : IsPrimitiveRoot v p)
    (hm : (block B p v).det ≠ 0) (hc : (block B k v).det ≠ 0) :
    rank (tile B p (p*a+k)) ≤ (((p*a+k).choose 2 : ℕ) : ℕ∞) := by
  by_contra e
  have hz : ∀ r ≤ (p*a+k).choose 2, g (tile B p (p*a+k)) r = 0 :=
    fun _ hr => by_contra fun g' => e (rank_le_of_ne _ hr g')
  have van := reduced_vanish B hp.pos hz (allocation hp.pos a hk)
  have hne : (reduced B p (p*a+k)).eval₂ (Int.castRingHom ℂ) v ≠ 0 := by
    rw [reduced_eval B hp.pos a hk hv.pow_eq_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
      (pow_ne_zero _ hm)) hc
  have hlow := mass_floor hp _ van hv hne
  exact (pow_lt_pow_right₀ (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
    (show allowance p a k*2 < (allowance p a k+1)*2 by omega)).not_ge
      (hlow.trans (mass_ceiling B hp a hk h))

theorem rank_full_corner (hp : p.Prime) (a : ℕ) (hk : k ≤ p)
    (h : ∀ i j : Fin k, B i.val j.val)
    {v : ℂ} (hv : IsPrimitiveRoot v p) (hm : (block B p v).det ≠ 0) :
    rank (tile B p (p*a+k)) ≤ (((p*a+k).choose 2 : ℕ) : ℕ∞) :=
  rank_of_corner B hp a hk (mass_full B hp hk h).le hv hm (full_ne B hk h hv)

/-- No bound on the number of periods. Only the first k by k corner
needs to be complete. The missing-entry counts refer to one period. -/
theorem rank_dense_tile {r c : ℕ} (hp : p.Prime) (a : ℕ) (hk : k ≤ p)
    (hr : ∀ i, (univ.filter fun j => ¬corner B p i j).card ≤ r)
    (hc : ∀ j, (univ.filter fun i => ¬corner B p i j).card ≤ c)
    (hsize : r*c < p) (h : ∀ i j : Fin k, B i.val j.val) :
    rank (tile B p (p*a+k)) ≤ (((p*a+k).choose 2 : ℕ) : ℕ∞) := by
  have hv := Complex.isPrimitiveRoot_exp p hp.ne_zero
  exact rank_full_corner B hp a hk h hv (nonsingular (corner B p) hv hr hc hsize)

/-- A final block of size p-1 can also have missing entries. -/
theorem rank_almost {r c h : ℕ} (hp : (k+1).Prime) (a : ℕ)
    (hr : ∀ i, (univ.filter fun j => ¬corner B (k+1) i j).card ≤ r)
    (hc : ∀ j, (univ.filter fun i => ¬corner B (k+1) i j).card ≤ c)
    (hsize : r*c < k+1)
    (hr' : ∀ i, (univ.filter fun j => ¬corner B k i j).card ≤ h)
    (hc' : ∀ j, (univ.filter fun i => ¬corner B k i j).card ≤ h)
    (hh : 4*h^2 < k) :
    rank (tile B (k+1) ((k+1)*a+k)) ≤ ((((k+1)*a+k).choose 2 : ℕ) : ℕ∞) := by
  obtain ⟨v,hv,hne⟩ := exists_cut (corner B k) hp hr' hc' hh
  exact rank_of_corner B hp a (Nat.le_succ _) (cap_almost B hp) hv
    (nonsingular (corner B (k+1)) hv hr hc hsize) hne

end BipartiteRank.Period
